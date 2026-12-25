module

public import Lane_Identification.BrownianAverages
public import Lane_Identification.Extension

@[expose] public section

/-!
# Preceding-interval SDE semantics versus local Itô integration

Stopping is only an intermediate argument. The final statement requires
no expectation bound on the original integrand, and no completion or
right-continuity of the input filtration.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal

namespace LSV.Identification

lemma itoSum_congr {f g W V : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (he : f =ᵐ[dt t] g) (hv : EqOn W V (Icc 0 t)) (n : ℕ) :
    itoSum f W t n = itoSum g V t n := by
  let δ := Lag.mesh t n
  have hd : 0 ≤ δ := by unfold δ Lag.mesh; positivity
  unfold itoSum
  apply Finset.sum_congr rfl
  intro k hk
  have h := Finset.mem_range.mp hk
  have hr (j : ℕ) (hj : j ≤ 2^n) : node δ j ∈ Icc 0 t := node_mem ⟨ht,le_rfl⟩ hj
  have hr' : ((k:ℝ)+1)*δ ∈ Icc 0 t := by
    simpa only [node,Nat.cast_succ] using hr (k+1) (Nat.succ_le_of_lt h)
  have ha : meanBefore f δ k = meanBefore g δ k := by
    cases k with
    | zero => simp [meanBefore]
    | succ k =>
      rw [Lag.average_succ,Lag.average_succ]
      congr 1
      have hsub := Lag.subset hd (Nat.lt_of_succ_lt h)
      change Lag.B (Lag.mesh t n) k ⊆ Lag.span (Lag.mesh t n) (2^n) at hsub
      rw [Lag.domain] at hsub
      exact integral_congr_ae (ae_mono (Measure.restrict_mono_set volume hsub) he)
  exact congrArg₂ (· * ·) ha (congrArg₂ (· - ·) (hv hr') (hv (hr k h.le)))

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 m} {H W : ℝ≥0 → Ω → ℝ}

lemma small_early_stops {τ : ℕ → Ω → WithTop ℝ≥0} (h : IsLocalizingSequence F τ P)
    (hm : Monotone τ) (t : ℝ≥0) :
    Tendsto (fun n => P {ω | τ n ω ≤ (t : WithTop ℝ≥0)}) atTop (𝓝 0) := by
  let E (n : ℕ) := {ω | τ n ω ≤ (t : WithTop ℝ≥0)}
  have ha : Antitone E := fun _ _ hij _ hj => (hm hij _).trans hj
  have hb : ∀ᵐ ω ∂P, ω ∉ ⋂ n, E n := by
    filter_upwards [h.tendsto_top] with ω hω
    obtain ⟨n,hn⟩ := (hω.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
    exact fun h' => hn.not_ge (mem_iInter.mp h' n)
  have he : P (⋂ n, E n) = 0 := by simpa only [not_not,ofPred_mem_eq] using ae_iff.mp hb
  rw [← he]
  exact tendsto_measure_iInter_atTop
    (fun n => (F.le t _ ((h.isStoppingTime n).measurableSet_le t)).nullMeasurableSet) ha
    ⟨0,measure_ne_top _ _⟩

theorem nnSum_local (hW : IsFilteredPreBrownianReal F W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω)) (hH : LocallyBrownianIntegrable F P H)
    (t : ℝ≥0) :
    TendstoInMeasure P (nnSum H W t) atTop (hW.localItoIntegral H t) := by
  obtain ⟨τ,hτ,hm,_,hi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  let G (j : ℕ) (s : ℝ≥0) (ω : Ω) := if (s:WithTop ℝ≥0) ≤ τ j ω then H s ω else 0
  have hG (j) : BrownianIntegrable F P (G j) := hi j
  intro ε hε
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  have hhalf := ENNReal.half_pos hδ.ne'
  obtain ⟨j,hj⟩ := ((ENNReal.tendsto_nhds_zero.mp (small_early_stops hτ hm t))
    (δ/2) hhalf).exists
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp (nnSum_ito hW hc (hG j) t ε hε))
    (δ/2) hhalf] with n hn
  let E := {ω | τ j ω ≤ (t:WithTop ℝ≥0)}
  let D := {ω | ε ≤ edist (nnSum (G j) W t n ω) (hW.itoIntegral (G j) t ω)}
  refine le_trans (b := P (E ∪ D)) (measure_mono_ae ?_)
    ((measure_union_le _ _).trans ((add_le_add hj hn).trans (ENNReal.add_halves δ).le))
  filter_upwards [hW.localItoIntegral_eq_itoIntegral_on_event_ae hc hH (hG j) t] with ω hω
  intro hbad
  by_cases h : τ j ω ≤ (t:WithTop ℝ≥0)
  · exact Or.inl h
  have he (s : ℝ≥0) (hs : s ∈ Ioc 0 t) : H s ω = G j s ω :=
    (ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans (le_of_not_ge h))).symm
  have he' : realView H ω =ᵐ[dt t] realView (G j) ω := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact he _ ⟨Real.toNNReal_pos.mpr hs.1,(Real.toNNReal_le_toNNReal_iff
      t.coe_nonneg).mpr hs.2 |>.trans Real.toNNReal_coe.le⟩
  right
  change ε ≤ edist (nnSum H W t n ω) (hW.localItoIntegral H t ω) at hbad
  rw [nnSum,itoSum_congr t.coe_nonneg he' (W := realView W ω) (V := realView W ω) (fun _ _ => rfl) n,hω he] at hbad
  exact hbad

lemma project_tendsto {S : Basis} {f : ℕ → S.Ω → ℝ} {u : S.Ω → ℝ} :
    TendstoInMeasure (productP S) (fun n p => f n p.1) atTop (fun p => u p.1) ↔
    TendstoInMeasure S.P f atTop u := by
  have he (ε : ℝ≥0∞) (n : ℕ) :
      productP S {p | ε ≤ edist (f n p.1) (u p.1)} =
      S.P {ω | ε ≤ edist (f n ω) (u ω)} := by
    have hh : {p : Expanded S | ε ≤ edist (f n p.1) (u p.1)} =
        {ω | ε ≤ edist (f n ω) (u ω)} ×ˢ (univ : Set TailSpace) := by
      ext p
      simp
    rw [hh,productP,Measure.prod_prod,measure_univ,mul_one]
  simp only [TendstoInMeasure,he]

lemma project_ae {S : Basis} {p : S.Ω → Prop} :
    (∀ᵐ ω ∂productP S, p ω.1) ↔ ∀ᵐ ω ∂S.P, p ω := by
  constructor
  · intro h
    filter_upwards [Measure.ae_ae_of_ae_prod h] with ω hω
    exact hω.exists.choose_spec
  exact Measure.quasiMeasurePreserving_fst.ae

variable {S : Basis} {T : ℝ} {B J : Proc S ℝ} {t : ℝ≥0}

lemma nnSum_agrees {H : ℝ≥0 → Expanded S → ℝ} (ht : (t:ℝ) ≤ T)
    (he : ∀ᵐ p ∂productP S, ∀ s ∈ Ioc 0 T, H s.toNNReal p = J s p.1) (B : Proc S ℝ) (n : ℕ) :
    nnSum H (driver T B) t n =ᵐ[productP S]
      (fun p => itoSum (fun s => J s p.1) (fun s => B s p.1) t n) := by
  filter_upwards [he] with p hp
  refine itoSum_congr t.coe_nonneg ?_ ?_ n
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hp _ ⟨hr.1,hr.2.trans ht⟩
  intro r hr
  have h : (r.toNNReal:ℝ) = r := Real.coe_toNNReal _ hr.1
  change driver T B r.toNNReal p = B r p.1
  rw [driver_on B (h.le.trans (hr.2.trans ht)),h]

/-- The usual local Itô integral and the paper's equation mean exactly the
same thing on the finite horizon once a predictable representative of
the integrand has been chosen. In particular the representative does
not add any past information to the original filtration. -/
theorem lag_iff_local (hT : 0 ≤ T) (hB : IsBrownian S T B) (ht : (t:ℝ) ≤ T)
    {Z : ℝ≥0 → Expanded S → ℝ}
    (hz : LocallyBrownianIntegrable (productF S T) (productP S) Z)
    (he : ∀ᵐ p ∂productP S, ∀ s ∈ Ioc 0 T, Z s.toNNReal p = J s p.1)
    (u : S.Ω → ℝ) :
    TendstoInMeasure S.P
      (fun n ω => itoSum (fun s => J s ω) (fun s => B s ω) t n) atTop u ↔
      (driver_brownian hT hB).localItoIntegral Z t =ᵐ[productP S] (fun p => u p.1) := by
  have hc := nnSum_local (driver_brownian hT hB) (driver_cont hT hB) hz t
  have hc' := TendstoInMeasure.congr_left (nnSum_agrees ht he B) hc
  rw [← project_tendsto]
  exact ⟨tendstoInMeasure_ae_unique hc',fun h => TendstoInMeasure.congr_right h hc'⟩

end LSV.Identification
