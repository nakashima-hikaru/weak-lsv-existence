/-
§8. A packet of fixed-law data; the auxiliary truncation decreases
the drift and can be removed by dominated convergence. This needs
no moment of v or inverse moment of m.
-/
module

public import Lane_Rigidity.Cutoff

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.RateApprox
open RateControl Young

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {v d A m : E → ℝ}

structure Law (μ : Measure E) (v d A m : E → ℝ) : Prop where
  ma : Measurable A
  mm : Measurable m
  mv : Measurable v
  md : Measurable d
  idrift : Integrable d μ
  rows : ∀ᵐ x ∂μ, 0 ≤ A x ∧ 0 < m x ∧ 0 ≤ v x ∧ d x = A x / m x * v x

theorem Law.nonneg (h : Law μ v d A m) : ∀ᵐ x ∂μ, 0 ≤ d x := by
  filter_upwards [h.rows] with x hx
  rw [hx.2.2.2]
  exact mul_nonneg (div_nonneg hx.1 hx.2.1.le) hx.2.2.1

def cutError (μ : Measure E) (v d A m : E → ℝ) (δ K : ℝ) :=
  ∫ x, |d x - cut δ K (A x) (m x) (v x)| ∂μ

theorem Law.cut_int (h : Law μ v d A m) {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K) :
    Integrable (fun x => cut δ K (A x) (m x) (v x)) μ :=
  RateApprox.cut_int hδ hK h.ma h.mm h.mv h.idrift h.rows

theorem Law.cutError_mono (h : Law μ v d A m) {δ δ' K K' : ℝ}
    (hδ : 0 < δ) (hK : 0 < K) (h₁ : δ ≤ δ') (h₂ : K ≤ K') :
    cutError μ v d A m δ K' ≤ cutError μ v d A m δ' K := by
  apply integral_mono_ae (h.idrift.sub (h.cut_int hδ (hK.trans_le h₂))).abs
    (h.idrift.sub (h.cut_int (hδ.trans_le h₁) hK)).abs
  filter_upwards [h.rows] with x hx
  have hu := (cut_bounds hδ (hK.trans_le h₂) hx.1 hx.2.1 hx.2.2.1).2.trans hx.2.2.2.ge
  have hv := cut_monotone hδ hK hx.1 hx.2.2.1 h₁ h₂ (m := m x)
  change |d x - cut δ K' (A x) (m x) (v x)| ≤ |d x - cut δ' K (A x) (m x) (v x)|
  rw [abs_of_nonneg (sub_nonneg.mpr hu), abs_of_nonneg (sub_nonneg.mpr (hv.trans hu))]
  exact sub_le_sub_left hv _

theorem Law.cutError_limit (h : Law μ v d A m) :
    Tendsto (fun n : ℕ => cutError μ v d A m (1 / ((n:ℝ)+1)) ((n:ℝ)+1))
      atTop (𝓝 0) := by
  have h₀ : (0:ℝ) = ∫ _:E, (0:ℝ) ∂μ := by simp
  conv_rhs => rw [h₀]
  unfold cutError
  refine tendsto_integral_of_dominated_convergence d ?_ h.idrift ?_ ?_
  · intro n
    exact (h.idrift.sub (h.cut_int (by positivity) (by positivity))).abs.aestronglyMeasurable
  · intro n
    filter_upwards [h.rows] with x hx
    obtain ⟨hl,hu⟩ := cut_bounds (by positivity : 0 < (1:ℝ) / ((n:ℝ)+1))
      (by positivity : 0 < (n:ℝ)+1) hx.1 hx.2.1 hx.2.2.1
    rw [Real.norm_eq_abs,abs_abs,abs_of_nonneg (sub_nonneg.mpr (hu.trans hx.2.2.2.ge))]
    exact sub_le_self _ hl
  · filter_upwards [h.rows] with x hx
    refine tendsto_const_nhds.congr' ?_
    have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
        tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (eventually_ge_atTop (1 / m x)),
      ht.eventually (eventually_ge_atTop (v x))] with n hn hn'
    have hd : 1 / ((n:ℝ)+1) ≤ m x := by
      rw [div_le_iff₀ (by positivity),mul_comm]
      exact (div_le_iff₀ hx.2.1).mp hn
    rw [cut_exact hd hn',← hx.2.2.2,sub_self,abs_zero]

theorem Law.choose_cut (h : Law μ v d A m) {e : ℝ} (he : 0 < e) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ cutError μ v d A m δ K ≤ e := by
  obtain ⟨n,hn⟩ := (h.cutError_limit.eventually_lt_const he).exists
  exact ⟨1 / ((n:ℝ)+1),(n:ℝ)+1,by positivity,by positivity,hn.le⟩

end LSV.RateApprox
