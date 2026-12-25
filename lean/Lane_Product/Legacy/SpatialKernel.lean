/- Forward-window auxiliary proof.
   Its use in the main proof is restricted to the upper bound for the narrowly continuous
   cumulative functions in §8, not to the full Radon assertion in §3. -/
/-
The smooth spatial probability density in Lemma 3.1. One fixed normalized
bump works for every scale. Both k_h and its first derivative are zero
at the ends of the closed test interval.
-/
module

public import Lane_Product.Legacy.Window
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace LSV.ProductMeasure.Forward

def bump : ContDiffBump (0 : ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
def base : ℝ → ℝ := bump.normed volume
def spatial (h u y : ℝ) := base ((y-u)/h) / h
def slope (h u y : ℝ) := deriv base ((y-u)/h) / h^2

theorem base_smooth : ContDiff ℝ ∞ base := bump.contDiff_normed

theorem base_small {x : ℝ} (hx : 1 ≤ |x|) : x ∉ tsupport base := by
  rw [base,bump.tsupport_normed_eq,Metric.mem_closedBall,Real.dist_eq,sub_zero]
  change ¬|x| ≤ 1/2
  linarith

variable {h u y : ℝ}

theorem spatial_small (hh : 0 < h) (hy : h ≤ |y-u|) :
    spatial h u y = 0 ∧ slope h u y = 0 := by
  have h₀ := base_small (x := (y-u)/h) (by
    rw [abs_div, abs_of_pos hh,le_div_iff₀ hh,one_mul]; exact hy)
  exact ⟨by rw [spatial,image_eq_zero_of_notMem_tsupport h₀,zero_div],
    by rw [slope,deriv_of_notMem_tsupport h₀,zero_div]⟩

theorem spatial_pos (hh : 0 < h) (u y : ℝ) : 0 ≤ spatial h u y :=
  div_nonneg (bump.nonneg_normed _) hh.le

theorem spatial_deriv (h u y : ℝ) :
    HasDerivAt (spatial h u) (slope h u y) y := by
  have h₁ := (((hasDerivAt_id' y).sub_const u).div_const h)
  have h₂ := (base_smooth.differentiable (by simp) ((y-u)/h)).hasDerivAt
  convert! (h₂.comp y h₁).div_const h using 1
  unfold slope
  ring

theorem spatial_smooth (h u : ℝ) : ContDiff ℝ ∞ (spatial h u) :=
  (base_smooth.comp ((contDiff_id.sub contDiff_const).div_const h)).div_const h

theorem slope_cont (h u : ℝ) : Continuous (slope h u) :=
  ((base_smooth.continuous_deriv (by simp)).comp
    ((continuous_id.sub continuous_const).div_const h)).div_const _

theorem spatial_int (hh : 0 < h) (u : ℝ) : Integrable (spatial h u) volume := by
  have h₀ := (integrable_comp_div_iff base hh.ne').mpr bump.integrable_normed
  exact ((measurePreserving_sub_right volume u).integrable_comp_of_integrable h₀).div_const h

theorem spatial_mass (hh : 0 < h) (u : ℝ) : ∫ y, spatial h u y = 1 := by
  unfold spatial
  rw [integral_div,integral_sub_right_eq_self (fun x => base (x/h)) u,
    Measure.integral_comp_div,abs_of_pos hh,smul_eq_mul,base,bump.integral_normed,
    mul_one,div_self hh.ne']

theorem spatial_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℝ), 0 < h → ∀ u y,
      |spatial h u y| ≤ C/h ∧ |slope h u y| ≤ C/h^2 := by
  have hc : HasCompactSupport base := bump.hasCompactSupport_normed
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuous base_smooth.continuous
  obtain ⟨B,hB⟩ := hc.deriv.exists_bound_of_continuous (base_smooth.continuous_deriv (by simp))
  refine ⟨max 1 (max A B),lt_max_of_lt_left zero_lt_one,?_⟩
  intro h hh u y
  rw [spatial,slope,abs_div,abs_div,abs_of_pos hh,abs_of_pos (sq_pos_of_pos hh)]
  simp only [Real.norm_eq_abs] at hA hB
  exact ⟨div_le_div_of_nonneg_right ((hA _).trans (le_max_of_le_right (le_max_left _ _))) hh.le,
    div_le_div_of_nonneg_right ((hB _).trans (le_max_of_le_right (le_max_right _ _))) (sq_nonneg _)⟩

end LSV.ProductMeasure.Forward
