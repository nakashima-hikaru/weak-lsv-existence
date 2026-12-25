module

public import LSV.Coordinates
public import LSV.BernsteinReference
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-!
# §2. Derivatives and the square-root drift

These are the derivatives used in the actual Itô formula. In particular,
the lower bound for the negative square-root drift is proved only in
the open interval where it is used.
-/

noncomputable section
open Set Filter Topology LSV.Coordinates
namespace LSV.BernsteinGrid

lemma phi_smooth : ContDiff ℝ 2 phi :=
  Real.contDiff_exp.div (contDiff_const.add Real.contDiff_exp) (fun _ ↦ by
    change 1 + Real.exp _ ≠ 0
    positivity)

lemma phi_derivative (x : ℝ) : HasDerivAt phi (phi x * (1-phi x)) x := by
  have h := Real.hasDerivAt_exp x
  have he := h.div (h.const_add 1) (by dsimp; positivity)
  convert he using 1
  · rfl
  rw [complement,phi]
  field_simp
  ring

lemma phi_d (x : ℝ) : deriv phi x = phi x * (1-phi x) := (phi_derivative x).deriv

lemma phi_dd (x : ℝ) : deriv (deriv phi) x = phi x * (1-phi x) * (1-2*phi x) := by
  have h := phi_derivative x
  rw [show deriv phi = fun x ↦ phi x * (1-phi x) from funext phi_d]
  have he : HasDerivAt (fun y ↦ phi y * (1-phi y)) (phi x * (1-phi x) * (1-2*phi x)) x := by
    convert h.mul (h.const_sub 1) using 1
    ring
  exact he.deriv

lemma sqrt_c2 : ContDiffOn ℝ 2 Real.sqrt (Ioi 0) :=
  fun _ h ↦ (Real.contDiffAt_sqrt (ne_of_gt h)).contDiffWithinAt

lemma sqrt_d {u : ℝ} (h : 0 < u) : deriv Real.sqrt u = 1/(2*√u) :=
  (Real.hasDerivAt_sqrt h.ne').deriv

lemma sqrt_dd {u : ℝ} (h : 0 < u) : deriv (deriv Real.sqrt) u = -1/(4*(√u)^3) := by
  have hd : deriv Real.sqrt =ᶠ[𝓝 u] (fun x ↦ (2*√x)⁻¹) := by
    filter_upwards [lt_mem_nhds h] with x hx
    rw [sqrt_d hx,one_div]
  have h₀ := Real.sqrt_pos.mpr h
  have hm := ((Real.hasDerivAt_sqrt h.ne').const_mul 2).inv
    (by dsimp; positivity)
  rw [hd.deriv_eq]
  exact hm.deriv.trans (by field_simp; ring)

theorem sqrtDrift {u : ℝ} (h : 0 < u) (w : ℝ) :
    deriv Real.sqrt u * (-(u*w)) +
      (1/2:ℝ) * deriv (deriv Real.sqrt) u * ((1-u)*(u*w)) =
      -((1+3*u)/(8*√u)) * w := by
  rw [sqrt_d h,sqrt_dd h]
  have hs := Real.sqrt_pos.mpr h
  field_simp
  rw [Real.sq_sqrt h.le]
  ring

lemma sqrtDrift_cost {u w : ℝ} (h : u ∈ Ioo (0:ℝ) 1) (hw : 0 ≤ w) :
    w ≤ 8 * ((1+3*u)/(8*√u) * w) := by
  have hs := Real.sqrt_pos.mpr h.1
  have he : (1:ℝ) ≤ 8 * ((1+3*u)/(8*√u)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith [h.1,Real.sqrt_le_one.mpr h.2.le]
  rw [← mul_assoc]
  exact le_mul_of_one_le_left hw he

lemma gen_ito (f : ℝ → ℝ) (u w : ℝ) :
    deriv f u * (-(u*w)) + (1/2:ℝ) * deriv (deriv f) u * ((1-u)*(u*w)) =
      w * gen f u := by
  unfold gen
  ring

end LSV.BernsteinGrid
