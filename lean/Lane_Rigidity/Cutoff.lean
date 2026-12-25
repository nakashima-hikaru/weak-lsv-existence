/-
§8 driftCutoff: the pointwise and integrated truncation estimates.
These use the actual drift for uniform integrability, not the
unweighted occupation law of the conditional denominator.
-/
module

public import Lane_Rigidity.Reciprocal
public import Lane_RateUI.Rate

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.RateApprox
open RateControl Young

def cut (δ K A m v : ℝ) := A * clippedInv δ m * min v K

theorem cut_bounds {δ K A m v : ℝ} (hδ : 0 < δ) (hK : 0 < K)
    (ha : 0 ≤ A) (hm : 0 < m) (hv : 0 ≤ v) :
    0 ≤ cut δ K A m v ∧ cut δ K A m v ≤ A / m * v := by
  have hc := (clippedInv_bounds hδ m).1
  have hu : A * clippedInv δ m ≤ A / m := by
    rw [clippedInv, ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_left ha hm (le_max_left _ _)
  unfold cut
  exact ⟨mul_nonneg (mul_nonneg ha hc.le) (le_min hv hK.le),
    mul_le_mul hu (min_le_left _ _) (le_min hv hK.le) (div_nonneg ha hm.le)⟩

theorem cut_exact {δ K A m v : ℝ} (hm : δ ≤ m) (hv : v ≤ K) :
    cut δ K A m v = A / m * v := by
  rw [cut,clippedInv,max_eq_left hm,min_eq_left hv,div_eq_mul_one_div A]

theorem cut_monotone {δ δ' K K' A m v : ℝ} (hδ : 0 < δ) (hK : 0 < K)
    (ha : 0 ≤ A) (hv : 0 ≤ v) (h₁ : δ ≤ δ') (h₂ : K ≤ K') :
    cut δ' K A m v ≤ cut δ K' A m v := by
  have hl := (clippedInv_bounds hδ m).1
  have hu : clippedInv δ' m ≤ clippedInv δ m :=
    one_div_le_one_div_of_le (hδ.trans_le (le_max_right _ _)) (max_le_max le_rfl h₁)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hu ha) (min_le_min le_rfl h₂)
    (le_min hv hK.le) (mul_nonneg ha hl.le)

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}
  {v d A m : E → ℝ} {δ K M : ℝ}

theorem cut_meas (hδ : 0 < δ) (K : ℝ) (ha : Measurable A)
    (hm : Measurable m) (hv : Measurable v) :
    Measurable (fun x => cut δ K (A x) (m x) (v x)) :=
  (ha.mul ((clippedInv_continuous hδ).measurable.comp hm)).mul (hv.min measurable_const)

theorem cut_int (hδ : 0 < δ) (hK : 0 < K) (ha : Measurable A)
    (hm : Measurable m) (hv : Measurable v)
    (hi : Integrable d μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ A x ∧ 0 < m x ∧ 0 ≤ v x ∧ d x = A x / m x * v x) :
    Integrable (fun x => cut δ K (A x) (m x) (v x)) μ := by
  apply hi.mono' (cut_meas hδ K ha hm hv).aestronglyMeasurable
  filter_upwards [hn] with x hx
  obtain ⟨hl,hu⟩ := cut_bounds hδ hK hx.1 hx.2.1 hx.2.2.1
  rw [Real.norm_eq_abs,abs_of_nonneg hl,hx.2.2.2]
  exact hu

omit [MeasurableSpace E] in
/-- The uniform tail cost is the first term. The other two terms
record only the *masses* of the two exceptional events. -/
theorem cut_split_point (hδ : 0 < δ) (hK : 0 < K) (hM : 0 < M) {x : E}
    (ha : 0 ≤ A x) (hm : 0 < m x) (hv : 0 ≤ v x) (hd : d x = A x / m x * v x) :
    |d x - cut δ K (A x) (m x) (v x)| ≤ tail d M x +
      M * (event {y | m y < δ} x + event {y | K < v y} x) := by
  obtain ⟨hl,hu⟩ := cut_bounds hδ hK ha hm hv
  have hu' := hu.trans hd.ge
  rw [abs_of_nonneg (sub_nonneg.mpr hu')]
  have hs := event_nn {y | m y < δ} x
  have ht := event_nn {y | K < v y} x
  by_cases hb : M < d x
  · rw [tail,ite_eq_left hb]
    exact (sub_le_self _ hl).trans (le_add_of_nonneg_right (mul_nonneg hM.le (add_nonneg hs ht)))
  rw [tail,ite_eq_right hb,zero_add]
  have hl' : d x - cut δ K (A x) (m x) (v x) ≤ M :=
    (sub_le_self _ hl).trans (le_of_not_gt hb)
  by_cases h : m x < δ
  · have he : event {y | m y < δ} x = 1 := indicator_of_mem h _
    rw [he]
    exact hl'.trans (le_mul_of_one_le_right hM.le (le_add_of_nonneg_right ht))
  by_cases k : K < v x
  · have he : event {y | K < v y} x = 1 := indicator_of_mem k _
    rw [he]
    exact hl'.trans (le_mul_of_one_le_right hM.le (le_add_of_nonneg_left hs))
  rw [cut_exact (le_of_not_gt h) (le_of_not_gt k), ← hd,sub_self]
  exact mul_nonneg hM.le (add_nonneg hs ht)

theorem cut_split [IsFiniteMeasure μ] (hδ : 0 < δ) (hK : 0 < K) (hM : 0 < M)
    (ha : Measurable A) (hm : Measurable m) (hv : Measurable v) (hd : Measurable d)
    (hi : Integrable d μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ A x ∧ 0 < m x ∧ 0 ≤ v x ∧ d x = A x / m x * v x) :
    (∫ x, |d x - cut δ K (A x) (m x) (v x)| ∂μ) ≤ (∫ x, tail d M x ∂μ) +
      M * ((∫ x, event {y | m y < δ} x ∂μ) + ∫ x, event {y | K < v y} x ∂μ) := by
  have h₁ := event_int (μ := μ) (measurableSet_lt hm (measurable_const (a := δ)))
  have h₂ := event_int (μ := μ) (measurableSet_lt (measurable_const (a := K)) hv)
  have hs : Integrable (fun x => M * (event {y | m y < δ} x + event {y | K < v y} x)) μ :=
    (h₁.add h₂).const_mul _
  rw [← integral_add h₁ h₂, ← integral_const_mul,
    ← integral_add (tail_int hi hd M) hs]
  apply integral_mono_ae (hi.sub (cut_int hδ hK ha hm hv hi hn)).abs
    ((tail_int hi hd _).add ((h₁.add h₂).const_mul _))
  filter_upwards [hn] with x hx
  exact cut_split_point hδ hK hM hx.1 hx.2.1 hx.2.2.1 hx.2.2.2

end LSV.RateApprox
