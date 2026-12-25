/-
§8, the three-term drift approximation estimate, before taking
the limsup. The order of substitutions keeps the denominator
error weighted by the reference rate.
-/
module

public import Lane_Rigidity.ContinuousTests

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology BoundedContinuousFunction unitInterval

namespace LSV.RateApprox
open RateControl Young BernsteinGrid RigidityGrid

variable {δ K L : ℝ}

def budget (δ K L x y z : ℝ) := K * x + (K / δ) * y + (L / δ) * z

theorem budget_mono (hδ : 0 < δ) (hK : 0 < K) (hL : 0 ≤ L)
    {x y z x' y' z' : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') :
    budget δ K L x y z ≤ budget δ K L x' y' z' :=
  add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx hK.le)
    (mul_le_mul_of_nonneg_left hy (div_nonneg hK.le hδ.le)))
    (mul_le_mul_of_nonneg_left hz (div_nonneg hL hδ.le))

theorem budget_point {A m v k b c : ℝ}
    (hδ : 0 < δ) (hK : 0 < K) (ha : 0 ≤ A) (hv : 0 ≤ v)
    (hk : 0 ≤ k ∧ k ≤ L) (hb : 0 ≤ b ∧ b ≤ 1 / δ) :
    |cut δ K A m v - k * b * c| ≤
      budget δ K L (A * |clippedInv δ m - b|) |A-k| |min v K - c| := by
  let z := min v K
  have hz : 0 ≤ z := le_min hv hK.le
  have hu : z ≤ K := min_le_right _ _
  have he : cut δ K A m v - k*b*c =
      A * (clippedInv δ m - b) * z + (A-k) * b * z + k * b * (z-c) := by
    unfold cut z
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hz,mul_comm K]
      exact mul_le_mul_of_nonneg_left hu (mul_nonneg ha (abs_nonneg _))
    · rw [abs_mul,abs_mul,abs_of_nonneg hb.1,abs_of_nonneg hz, mul_assoc,
        mul_comm (K / δ)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [div_eq_mul_one_div K, mul_comm K]
      exact mul_le_mul hb.2 hu hz (one_div_pos.mpr hδ).le
  · rw [abs_mul,abs_mul,abs_of_nonneg hk.1,abs_of_nonneg hb.1,div_eq_mul_one_div L]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hk.2 hb.2 hb.1 (hk.1.trans hk.2)) (abs_nonneg _)

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
  {v d A m k b c : E → ℝ}

theorem integrable_bound (hf : Measurable k)
    (hb : ∀ x, 0 ≤ k x ∧ k x ≤ K) : Integrable k μ := by
  apply (integrable_const K).mono' hf.aestronglyMeasurable
  exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]; exact (hb x).2

omit [MeasurableSpace E] in
theorem triple_bound (hk : ∀ x, 0 ≤ k x ∧ k x ≤ L)
    (hb : ∀ x, 0 ≤ b x ∧ b x ≤ 1 / δ) (hc : ∀ x, 0 ≤ c x ∧ c x ≤ K)
    (x : E) : 0 ≤ k x * b x * c x ∧ k x * b x * c x ≤ L * (1 / δ) * K := by
  have hL := (hk x).1.trans (hk x).2
  have hδ := (hb x).1.trans (hb x).2
  exact ⟨mul_nonneg (mul_nonneg (hk x).1 (hb x).1) (hc x).1,
    mul_le_mul (mul_le_mul (hk x).2 (hb x).2 (hb x).1 hL) (hc x).2 (hc x).1
      (mul_nonneg hL hδ)⟩

theorem Law.budget (h : Law μ v d A m) (hi : Integrable A μ)
    (hδ : 0 < δ) (hK : 0 < K)
    (hm : Measurable k) (hk : ∀ x, 0 ≤ k x ∧ k x ≤ L)
    (hbm : Measurable b) (hb : ∀ x, 0 ≤ b x ∧ b x ≤ 1 / δ)
    (hcm : Measurable c) (hc : ∀ x, 0 ≤ c x ∧ c x ≤ K) :
    (∫ x, |cut δ K (A x) (m x) (v x) - k x * b x * c x| ∂μ) ≤
      budget δ K L (∫ x, A x * |clippedInv δ (m x) - b x| ∂μ)
        (∫ x, |A x - k x| ∂μ) (∫ x, |min (v x) K - c x| ∂μ) := by
  have hk' : Integrable (fun x => k x * b x * c x) μ :=
    integrable_bound ((hm.mul hbm).mul hcm) (triple_bound hk hb hc)
  have hp : Integrable (fun x => A x * |clippedInv δ (m x) - b x|) μ := by
    refine hi.mul_bdd (c := 1 / δ)
      (absdiff_meas ((clippedInv_continuous hδ).measurable.comp h.mm) hbm).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_abs]
    exact abs_sub_le_window ⟨(clippedInv_bounds hδ _).1.le,(clippedInv_bounds hδ _).2⟩ (hb x)
  have hq : Integrable (fun x => |A x - k x|) μ :=
    (hi.sub (integrable_bound (μ := μ) hm hk)).abs
  have hr : Integrable (fun x => |min (v x) K - c x|) μ := by
    refine (integrable_const K).mono'
      (absdiff_meas (h.mv.min measurable_const) hcm).aestronglyMeasurable ?_
    filter_upwards [h.rows] with x hx
    rw [Real.norm_eq_abs,abs_abs]
    exact abs_sub_le_window ⟨le_min hx.2.2.1 hK.le,min_le_right _ _⟩ (hc x)
  have hall := ((hp.const_mul K).add (hq.const_mul (K / δ))).add (hr.const_mul (L / δ))
  simp only [Pi.add_def] at hall
  unfold RateApprox.budget
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add (hp.const_mul K) (hq.const_mul (K / δ))]
  have hpq := (hp.const_mul K).add (hq.const_mul (K/δ))
  simp only [Pi.add_def] at hpq
  rw [← integral_add hpq (hr.const_mul (L / δ))]
  apply integral_mono_ae ((h.cut_int hδ hK).sub hk').abs hall
  filter_upwards [h.rows] with x hx
  exact budget_point hδ hK hx.1 hx.2.2.1 (hk x) (hb x)

omit [IsFiniteMeasure μ] in
theorem triangle_int {f g w : E → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hw : Integrable w μ) :
    (∫ x, |f x - w x| ∂μ) ≤ (∫ x, |f x - g x| ∂μ) + ∫ x, |g x - w x| ∂μ := by
  have h₁ : Integrable (fun x => |f x - g x|) μ := (hf.sub hg).abs
  have h₂ : Integrable (fun x => |g x - w x|) μ := (hg.sub hw).abs
  rw [← integral_add h₁ h₂]
  exact integral_mono (hf.sub hw).abs (h₁.add h₂) fun x => abs_sub_le _ _ _

end LSV.RateApprox
