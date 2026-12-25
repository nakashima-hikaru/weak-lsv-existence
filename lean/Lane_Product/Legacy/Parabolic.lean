/- Forward-window auxiliary proof.
   Its use in the main proof is restricted to the upper bound for the narrowly continuous
   cumulative functions in §8, not to the full Radon assertion in §3. -/
/-
Parabolic averaging kernels of Lemma 3.1. The time profile is supported
at *negative* lags so that, in convolution, one reads future times.
-/
module

public import Lane_Product.Legacy.MovingAverage
public import Lane_Product.Legacy.SpatialKernel

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace LSV.ProductMeasure.Forward
open Smoothing

structure Profile (k : ℝ → ℝ) (r : ℝ) : Prop where
  measurable : Measurable k
  nonneg : ∀ y, 0 ≤ k y
  int : Integrable k volume
  mass : (∫ y, k y) = 1
  supp : ∀ y, r < |y| → k y = 0

def timeLag (h : ℝ) : ℝ → ℝ :=
  (Ico (-(h^2)) 0).indicator (fun _ => (h^2)⁻¹)

def spaceBox (a : ℝ) : ℝ → ℝ :=
  (Icc (-a) a).indicator (fun _ => (2*a)⁻¹)

theorem time_profile {h : ℝ} (hh : 0 < h) : Profile (timeLag h) (h^2) := by
  unfold timeLag
  refine ⟨measurable_const.indicator measurableSet_Ico,
    fun _ => indicator_nonneg (fun _ _ => by positivity) _,
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)),?_,?_⟩
  · rw [integral_indicator_const _ measurableSet_Ico,smul_eq_mul,
      Real.volume_real_Ico_of_le (by simp [sq_nonneg]),sub_neg_eq_add,zero_add,
      mul_inv_cancel₀ (pow_ne_zero _ hh.ne')]
  · intro y hy
    apply indicator_of_notMem
    intro h
    rw [abs_of_nonpos h.2.le] at hy
    exact (not_lt_of_ge (neg_le.mp h.1)) hy

theorem box_profile {a : ℝ} (ha : 0 < a) : Profile (spaceBox a) a := by
  unfold spaceBox
  refine ⟨measurable_const.indicator measurableSet_Icc,
    fun _ => indicator_nonneg (fun _ _ => by positivity) _,
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)),?_,?_⟩
  · rw [integral_indicator_const _ measurableSet_Icc,smul_eq_mul,
      Real.volume_real_Icc_of_le (by linarith),sub_neg_eq_add,← two_mul,
      mul_inv_cancel₀ (by positivity)]
  · exact fun y hy => indicator_of_notMem (fun ht => not_lt_of_ge (abs_le.mpr ht) hy) _

theorem middle_profile {h : ℝ} (hh : 0 < h) : Profile (spatial h 0) h :=
  ⟨(spatial_smooth h 0).continuous.measurable, spatial_pos hh 0, spatial_int hh 0,
    spatial_mass hh 0, fun y hy => (spatial_small hh (by simpa using hy.le : h ≤ |y-0|)).1⟩

variable (h : ℕ → ℝ) (hp : ∀ i, 0 < h i) (ht : Tendsto h atTop (𝓝 0))

def parabolic (h : ℕ → ℝ) (hp : ∀ i, 0 < h i) (ht : Tendsto h atTop (𝓝 0))
    (k : ℕ → ℝ → ℝ) {r : ℕ → ℝ}
    (hk : ∀ i, Profile (k i) (r i)) (hr : Tendsto r atTop (𝓝 0)) :
    Mollifier (volume : Measure Point) where
  K i p := timeLag (h i) p.1 * k i p.2
  r i := max ((h i)^2) (r i)
  measurable i := ((time_profile (hp i)).measurable.comp measurable_fst).mul
    ((hk i).measurable.comp measurable_snd)
  nonneg i p := mul_nonneg ((time_profile (hp i)).nonneg _) ((hk i).nonneg _)
  integrable i := (time_profile (hp i)).int.mul_prod (hk i).int
  unit i := by
    change (∫ z : Point, timeLag (h i) z.1 * k i z.2 ∂(volume.prod volume)) = 1
    rw [integral_prod_mul,(time_profile (hp i)).mass,(hk i).mass,one_mul]
  supp i p ha := by
    rw [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero,
      Real.dist_eq,Real.dist_eq,sub_zero,sub_zero] at ha
    rcases lt_max_iff.mp ha with h₁|h₂
    · rw [(time_profile (hp i)).supp _ (lt_of_le_of_lt (le_max_left _ _) h₁),zero_mul]
    · rw [(hk i).supp _ (lt_of_le_of_lt (le_max_right _ _) h₂),mul_zero]
  shrinks := by simpa using (ht.pow 2).max hr

def middle (h : ℕ → ℝ) (hp : ∀ i, 0 < h i) (ht : Tendsto h atTop (𝓝 0)) :=
  parabolic h hp ht (fun i => spatial (h i) 0) (fun i => middle_profile (hp i)) ht

def box (h : ℕ → ℝ) (hp : ∀ i, 0 < h i) (ht : Tendsto h atTop (𝓝 0))
    (a : ℝ) (ha : 0 < a) :=
  parabolic h hp ht (fun i => spaceBox (a * h i)) (r := fun i => a * h i)
    (fun i => box_profile (mul_pos ha (hp i))) (by simpa using ht.const_mul a)

end LSV.ProductMeasure.Forward
