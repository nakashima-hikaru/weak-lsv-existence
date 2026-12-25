module

public import Lane_Identification.DenseSamples

@[expose] public section

/-!
# §8. From bounded square tests to the lagged stochastic integral

No square-integrability of the limiting martingale part is inserted as
a premise. Bounded tests suffice and give the moment bound themselves.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open scoped ENNReal BoundedContinuousFunction

namespace LSV.Identification

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

lemma cap_integrable {f : Ω → ℝ} (hm : Measurable f) (P : Measure Ω)
    [IsFiniteMeasure P] (B : ℝ) (hB : 0 ≤ B) :
    Integrable (fun ω => min (f ω ^ 2) B) P := by
  have hm' : Measurable (fun ω => min (f ω ^ 2) B) :=
    (hm.pow_const 2).min measurable_const
  apply (integrable_const B).mono' hm'.aestronglyMeasurable
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (sq_nonneg _) hB)]
    exact min_le_right _ _

theorem square_of_caps {f : Ω → ℝ} (hm : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ B : ℝ, 0 ≤ B → (∫ ω, min (f ω ^ 2) B ∂P) ≤ C) :
    MemLp f 2 P ∧ (∫ ω, (f ω)^2 ∂P) ≤ C := by
  let q (n : ℕ) (ω : Ω) := ENNReal.ofReal (min (f ω ^ 2) (n:ℝ))
  have hq (n : ℕ) : Measurable (q n) :=
    ((hm.pow_const 2).min measurable_const).ennreal_ofReal
  have hmono : Monotone q :=
    fun _ _ h ω => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr h))
  have he (ω : Ω) : ENNReal.ofReal (f ω ^ 2) = ⨆ n, q n ω := by
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n,hn⟩ := exists_nat_ge (f ω ^ 2)
    exact le_iSup_of_le n (by simp [q,hn])
  have hb : (∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P) ≤ ENNReal.ofReal C := by
    simp_rw [he]
    rw [lintegral_iSup hq hmono]
    refine iSup_le fun n => ?_
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have hc := ofReal_integral_eq_lintegral_ofReal (cap_integrable hm P n hn)
      (Eventually.of_forall fun _ => le_min (sq_nonneg _) hn)
    exact hc.symm.le.trans (ENNReal.ofReal_le_ofReal (h n hn))
  have hnn : 0 ≤ᵐ[P] fun ω => (f ω)^2 := Eventually.of_forall fun _ => sq_nonneg _
  have hi : Integrable (fun ω => f ω^2) P :=
    ⟨(hm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).mpr (lt_of_le_of_lt hb ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn] at hb
  exact ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi,
    (ENNReal.ofReal_le_ofReal_iff hC).mp hb⟩

theorem inMeasure_of_square {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hi : ∀ n, Integrable (fun ω => (X n ω - Y ω)^2) P)
    (hc : Tendsto (fun n => ∫ ω, (X n ω - Y ω)^2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P X atTop Y := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have ht := hc.div_const (ε^2)
  rw [zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => measureReal_nonneg) ?_
  intro n
  apply (le_div_iff₀' (sq_pos_of_pos hε)).mpr
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => sq_nonneg _) (hi n) (ε^2))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine measureReal_mono ?_
  intro ω h
  have h' : ε ≤ ‖X n ω - Y ω‖ := h
  rw [Real.norm_eq_abs] at h'
  change ε^2 ≤ (X n ω - Y ω)^2
  simpa only [sq_abs] using pow_le_pow_left₀ hε.le h' 2

variable {S : Basis} {E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {X : Proc S E} {x : E}
  {W : Proc S ℝ} {T t K : ℝ} {g : ℝ × E → ℝ} {M : S.Ω → ℝ}

def sampleSum (W : Proc S ℝ) (X : Proc S E) (q : ℝ × E → ℝ) (t : ℝ) (n : ℕ) :=
  integralSum W (Lag.mesh t n) (2^n) (left X q (Lag.mesh t n))

def lagSum (W : Proc S ℝ) (f : S.Ω → ℝ → ℝ) (t : ℝ) (n : ℕ) (ω : S.Ω) :=
  itoSum (f ω) (fun s => W s ω) t n

lemma lagSum_eq (W : Proc S ℝ) (f : S.Ω → ℝ → ℝ) (t : ℝ) (n : ℕ) :
    lagSum W f t n = integralSum W (Lag.mesh t n) (2^n) (history f (Lag.mesh t n)) := by
  funext ω
  simp only [lagSum,itoSum,integralSum,Lag.mesh,history,inc,node,Nat.cast_succ]

/-- The bounded version of the square-test inequality after taking the
joint weak limit. A finite loss K is harmless. -/
def SquareTests (S : Basis) (W : Proc S ℝ) (X : Proc S E) (g : ℝ × E → ℝ)
    (t K : ℝ) (M : S.Ω → ℝ) : Prop :=
  ∀ (q : ℝ × E →ᵇ ℝ) (n : ℕ) (B : ℝ), 0 ≤ B →
    (∫ ω, min ((M ω - sampleSum W X q t n ω)^2) B ∂S.P) ≤
      K * cost S.P t (observed X g) (sampled X q t n)

lemma sampleSum_meas (hW : IsBrownian S T W) (hx : Paths S T X x)
    (q : ℝ × E →ᵇ ℝ) (t : ℝ) (n : ℕ) :
    Measurable (sampleSum W X q t n) := by
  have hw (r : ℝ) : Measurable (W r) :=
    hW.1.joint.comp (measurable_const.prodMk measurable_id)
  unfold sampleSum integralSum
  apply Finset.measurable_fun_sum
  intro k _
  exact (left_meas hx q.continuous.measurable _ k).mul ((hw _).sub (hw _))

lemma sample_square (hW : IsBrownian S T W) (hx : Paths S T X x)
    (hM : Measurable M) (hK : 0 ≤ K) (h : SquareTests S W X g t K M)
    (q : ℝ × E →ᵇ ℝ) (n : ℕ) :
    MemLp (M - sampleSum W X q t n) 2 S.P ∧
    (∫ ω, (M ω - sampleSum W X q t n ω)^2 ∂S.P) ≤
      K * cost S.P t (observed X g) (sampled X q t n) :=
  square_of_caps (hM.sub (sampleSum_meas hW hx q t n))
    (mul_nonneg hK (cost_nonneg _ _ _ _)) (h q n)

variable [CompleteSpace E]

theorem compare_sums (hW : IsBrownian S T W) (hx : Paths S T X x)
    (hg : Measurable g) (ht : 0 < t) (htT : t ≤ T)
    (hi : MemLp (Function.uncurry (observed X g)) 2 (clock S.P t))
    (q : ℝ × E →ᵇ ℝ) (n : ℕ) :
    MemLp (lagSum W (observed X g) t n) 2 S.P ∧ MemLp (sampleSum W X q t n) 2 S.P ∧
    (∫ ω, (lagSum W (observed X g) t n ω - sampleSum W X q t n ω)^2 ∂S.P) =
      cost S.P t (delay (observed X g) t n) (sampled X q t n) := by
  rw [lagSum_eq]
  exact integralSum_distance hW (Lag.mesh_pos ht n).le (last_node t n) htT
    (X := history (observed X g) (Lag.mesh t n)) (Y := left X q (Lag.mesh t n))
    (fun _ hk => mean_known hx hg (Lag.mesh_pos ht n) ((last_node t n).le.trans htT) hk)
    (fun _ hk => history_memLp (observed_meas hx hg) hi
      (Lag.mesh_pos ht n) (last_node t n).le hk)
    (fun _ hk => left_knownAt hx q.continuous.measurable (Lag.mesh_pos ht n).le hk
      ((last_node t n).le.trans htT))
    (fun _ _ => left_memLp hx q _ _)

theorem identify_at_time (hW : IsBrownian S T W) (hx : Paths S T X x)
    (hg : Measurable g) (ht : 0 < t) (htT : t ≤ T)
    (hi : MemLp (Function.uncurry (observed X g)) 2 (clock S.P t))
    (hM : Measurable M) (hK : 0 ≤ K) (h : SquareTests S W X g t K M) :
    MemLp M 2 S.P ∧
    Tendsto (fun n => ∫ ω, (lagSum W (observed X g) t n ω - M ω)^2 ∂S.P)
      atTop (𝓝 0) ∧
    TendstoInMeasure S.P (lagSum W (observed X g) t) atTop M := by
  have hc := compare_sums hW hx hg ht htT hi
  have hb := sample_square hW hx hM hK h
  have hm : MemLp M 2 S.P := by
    have hh := (hb 0 0).1.add (hc 0 0).2.1
    rwa [sub_add_cancel] at hh
  have hh : Tendsto (fun n => ∫ ω, (lagSum W (observed X g) t n ω - M ω)^2 ∂S.P)
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let δ := ε / (32*(K+1))
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨q,hq⟩ := exists_continuous_approx hx hg hi hδ
    filter_upwards [(delay_cost ht (observed_meas hx hg) hi).eventually (gt_mem_nhds hδ),
      (sampled_cost ht htT hx q).eventually (gt_mem_nhds hδ)] with n hn hd
    obtain ⟨hl,hs,he⟩ := hc q n
    have h1 := rough_triangle hl hs hm
    have h2 := (hb q n).2
    have h3 := cost_triangle (delay_memLp ht (observed_meas hx hg) hi n) hi
      (sampled_memLp ht hx q n)
    have h4 := cost_triangle hi (observed_memLp hx q t) (sampled_memLp ht hx q n)
    rw [cost_symm S.P t (sampled X q t n) (observed X q)] at hd
    have h5 : cost S.P t (observed X g) (sampled X q t n) ≤ 4*δ := by linarith
    have h6 : (∫ ω, (sampleSum W X q t n ω - M ω)^2 ∂S.P) =
        ∫ ω, (M ω - sampleSum W X q t n ω)^2 ∂S.P :=
      integral_congr_ae (Eventually.of_forall fun ω => by ring)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    have h7 : δ * (32*(K+1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h5 hK, mul_nonneg hK hδ.le]
  exact ⟨hm,hh,inMeasure_of_square (fun n => ((hc 0 n).1.sub hm).integrable_sq) hh⟩

end LSV.Identification
