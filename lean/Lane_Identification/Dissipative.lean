module

public import Lane_Identification.FiniteIto
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import LSV.MartingaleLaw

@[expose] public section

/-!
# Positive dissipative Itô processes are supermartingales

The proof uses Brownian-integrable stops of the diffusion only. All tests
are in the stated filtration; no usual conditions or representation for
arbitrary martingales are invoked.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal

namespace LSV.Identification

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}

lemma integral_of_eventual_bound {f : Ω → ℝ} {g : ℕ → Ω → ℝ} {C : ℝ}
    (hf : Measurable f) (hn : 0 ≤ᵐ[P] f) (hi : ∀ n, Integrable (g n) P)
    (hg : ∀ n, 0 ≤ᵐ[P] g n) (he : ∀ n, ∫ ω, g n ω ∂P = C)
    (h : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, f ω ≤ g n ω) :
    Integrable f P ∧ (∫ ω, f ω ∂P) ≤ C := by
  have hc : 0 ≤ C := by rw [← he 0]; exact integral_nonneg_of_ae (hg 0)
  have hb : (∫⁻ ω, ENNReal.ofReal (f ω) ∂P) ≤ ENNReal.ofReal C := by
    refine le_trans ?_ ((lintegral_liminf_le' (u := atTop)
      (f := fun n ω => ENNReal.ofReal (g n ω)) (fun n =>
        (hi n).aemeasurable.ennreal_ofReal)).trans ?_)
    · apply lintegral_mono_ae
      filter_upwards [h] with ω hω
      rw [liminf_eq]
      exact le_sSup (hω.mono fun _ hn' => ENNReal.ofReal_le_ofReal hn')
    simp_rw [← fun n => ofReal_integral_eq_lintegral_ofReal (hi n) (hg n), he]
    exact (liminf_const _).le
  have hif : Integrable f P := ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hn).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hif hn] at hb
  exact ⟨hif,(ENNReal.ofReal_le_ofReal_iff hc).mp hb⟩

omit m in
lemma stop_inc {X I : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0} {ω : Ω}
    (hst : s ≤ t) (hn : ∀ u, 0 ≤ X u ω)
    (hd : ∀ u, s ≤ u → X u ω ≤ X s ω + I u ω - I s ω)
    (τ : Ω → WithTop ℝ≥0) :
    0 ≤ X s ω + stoppedProcess I τ t ω - stoppedProcess I τ s ω := by
  rcases le_total (s:WithTop ℝ≥0) (τ ω) with h1|h1
  · rw [stoppedProcess_eq_of_le h1]
    rcases le_total (t:WithTop ℝ≥0) (τ ω) with h2|h2
    · rw [stoppedProcess_eq_of_le h2]
      exact (hn _).trans (hd _ hst)
    rw [stoppedProcess_eq_of_ge h2]
    apply (hn _).trans
    apply hd
    cases h : τ ω with
    | top => exact absurd (h ▸ h2) (WithTop.coe_lt_top _).not_ge
    | coe u => exact WithTop.coe_le_coe.mp (h ▸ h1)
  rw [stoppedProcess_eq_of_ge h1,stoppedProcess_eq_of_ge
    (h1.trans (WithTop.coe_le_coe.mpr hst)),add_sub_cancel_right]
  exact hn _

variable {F : Filtration ℝ≥0 m} {X A H W : ℝ≥0 → Ω → ℝ}

lemma dissipative_inc (hX : IsItoProcess F W P X A H)
    (ha : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ᵐ s ∂nnvolume.restrict (Ioc 0 t), A s ω ≤ 0)
    (s : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ u, s ≤ u → X u ω ≤ X s ω +
      hX.isFilteredPreBrownian.localItoIntegral H u ω -
      hX.isFilteredPreBrownian.localItoIntegral H s ω := by
  filter_upwards [ha,hX.eq_indist,hX.ae_integrableOn_drift] with ω h1 h2 h3 u hu
  have hle := setIntegral_mono_set (s := Ioc 0 s) (h3 u).neg
    (show 0 ≤ᵐ[nnvolume.restrict (Ioc 0 u)] fun t => -A t ω from
      (h1 u).mono fun _ ht => neg_nonneg.mpr ht)
    (Eventually.of_forall (Ioc_subset_Ioc_right hu))
  simp only [Pi.neg_apply,integral_neg] at hle
  rw [h2 u,h2 s]
  linarith

lemma dissipative_setIntegral [IsFiniteMeasure P] (hX : IsItoProcess F W P X A H)
    (ha : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ᵐ s ∂nnvolume.restrict (Ioc 0 t), A s ω ≤ 0)
    (hn : ∀ᵐ ω ∂P, ∀ u, 0 ≤ X u ω)
    {s t : ℝ≥0} (hst : s ≤ t) {E : Set Ω} (hE : MeasurableSet[F s] E)
    (hi : Integrable (X s) P) :
    IntegrableOn (X t) E P ∧ (∫ ω in E, X t ω ∂P) ≤ ∫ ω in E, X s ω ∂P := by
  let hW := hX.isFilteredPreBrownian
  have hc := hX.ae_continuous_W
  have hH := hX.locallyBrownianIntegrable_diff
  obtain ⟨τ,hτ,_,_,ht⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  let I := hW.localItoIntegral H
  let J (n : ℕ) := hW.itoIntegral (fun u ω => if (u:WithTop ℝ≥0) ≤ τ n ω then H u ω else 0)
  have hm (n : ℕ) : Martingale (J n) F P := hW.martingale_itoIntegral hc (ht n)
  have hj (n : ℕ) : stoppedProcess I (τ n) ≡ᵐ[P] J n :=
    hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH (hτ.isStoppingTime n) (ht n)
  let g (n : ℕ) (ω : Ω) := X s ω + J n t ω - J n s ω
  have hd := dissipative_inc hX ha s
  refine integral_of_eventual_bound (g := g)
    ((hX.stronglyAdapted_X t).measurable.mono (F.le _) le_rfl)
    (ae_restrict_of_ae (hn.mono fun ω h => h t))
    (fun n => ((hi.add ((hm n).integrable t)).sub ((hm n).integrable s)).integrableOn) ?_ ?_ ?_
  · intro n
    apply ae_restrict_of_ae
    filter_upwards [hn,hd,hj n] with ω hp hq hr
    change 0 ≤ X s ω + J n t ω - J n s ω
    rw [← hr s,← hr t]
    exact stop_inc hst hp hq (τ n)
  · intro n
    unfold g
    erw [integral_sub (hi.add ((hm n).integrable t)).integrableOn ((hm n).integrable s).integrableOn,
      integral_add hi.integrableOn ((hm n).integrable t).integrableOn,
      (hm n).setIntegral_eq hst hE,add_sub_cancel_right]
  apply ae_restrict_of_ae
  filter_upwards [hd,hτ.tendsto_top,ae_all_iff.mpr hj] with ω hp hq hr
  filter_upwards [hq.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))] with n h
  change X t ω ≤ X s ω + J n t ω - J n s ω
  rw [← hr n t,← hr n s,stoppedProcess_eq_of_le h.le,
    stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hst).trans h.le)]
  exact hp t hst

/-- Setwise formulation useful for descending back from the extension. -/
def SuperOn (S : Basis) (T : ℝ) (X : Proc S ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, Integrable (X t) S.P) ∧
  ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
    ∀ E : Set S.Ω, MeasurableSet[S.F s] E →
      (∫ ω in E, X t ω ∂S.P) ≤ ∫ ω in E, X s ω ∂S.P

section Descent

variable {S : Basis} {T : ℝ} {V : Proc S ℝ} {v : ℝ}
  {X' A' H' W' : ℝ≥0 → Expanded S → ℝ}

lemma mp_first (S : Basis) : MeasurePreserving Prod.fst (productP S) S.P :=
  ⟨measurable_fst,Measure.fst_prod⟩

lemma setIntegral_fst {E : Set S.Ω} (he : MeasurableSet E)
    {f : S.Ω → ℝ} (hf : Measurable f) :
    (∫ p in Prod.fst ⁻¹' E, f p.1 ∂productP S) = ∫ ω in E, f ω ∂S.P := by
  have h := integral_map (μ := productP S) measurable_fst.aemeasurable
      (hf.indicator he).aestronglyMeasurable
  rw [(mp_first S).map_eq,integral_indicator he] at h
  rw [h,← integral_indicator (he.preimage measurable_fst)]
  rfl

lemma super_on (hT : 0 ≤ T) (hv : Paths S T V v)
    (hX : IsItoProcess (productF S T) W' (productP S) X' A' H')
    (hx : X' ≡ᵐ[productP S] freeze T V)
    (ha : ∀ᵐ p ∂productP S, ∀ t : ℝ≥0, ∀ᵐ s ∂nnvolume.restrict (Ioc 0 t), A' s p ≤ 0)
    (hn : ∀ᵐ p ∂productP S, ∀ u, 0 ≤ X' u p) :
    SuperOn S T V := by
  have hm (t : ℝ) : Measurable (V t) := hv.joint.comp (measurable_const.prodMk measurable_id)
  have he (s : ℝ) (hs : s ∈ Icc 0 T) : X' s.toNNReal =ᵐ[productP S]
      fun p => V s p.1 := by
    filter_upwards [hx] with p hp
    simp only [hp,freeze,clamp,Real.coe_toNNReal _ hs.1,min_eq_left hs.2]
  have hi0 : Integrable (X' 0) (productP S) := by
    refine (integrable_const v).congr ?_
    filter_upwards [hx,(mp_first S).quasiMeasurePreserving.ae hv.starts] with p hp hv'
    simp only [hp,freeze,clamp,NNReal.coe_zero,min_eq_left hT]
    exact hv'.symm
  have hi (t : ℝ≥0) : Integrable (X' t) (productP S) :=
    integrableOn_univ.mp (dissipative_setIntegral hX ha hn (show 0 ≤ t from zero_le) MeasurableSet.univ hi0).1
  refine ⟨fun t ht => ((mp_first S).integrable_comp
    (hm t).aestronglyMeasurable).mp ((hi _).congr (he _ ht)),?_⟩
  intro s t hs hst ht E hE
  have hss : s ∈ Icc 0 T := ⟨hs,hst.trans ht⟩
  have he' : MeasurableSet E := S.F.le _ _ hE
  have hp : MeasurableSet[productF S T s.toNNReal] (Prod.fst ⁻¹' E) := by
    have hE' : MeasurableSet[S.F (clamp T s.toNNReal)] E := by
      rw [show clamp T s.toNNReal = s by unfold clamp; rw [Real.coe_toNNReal _ hs,min_eq_left hss.2]]
      exact hE
    exact @measurable_fst _ _ (S.F (clamp T s.toNNReal)) (tailF (extra T s.toNNReal)) _ hE'
  have hle := (dissipative_setIntegral hX ha hn (Real.toNNReal_mono hst) hp (hi _)).2
  rw [← setIntegral_fst he' (hm s),← setIntegral_fst he' (hm t),
    ← integral_congr_ae (ae_restrict_of_ae (he s hss)),
    ← integral_congr_ae (ae_restrict_of_ae (he t ⟨hs.trans hst,ht⟩))]
  exact hle

end Descent

end LSV.Identification
