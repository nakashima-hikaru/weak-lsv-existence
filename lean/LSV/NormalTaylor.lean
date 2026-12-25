module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lemma 6.1. Global Taylor estimates for the characteristic test

Both a quadratic and a cubic bound on the jump remainder are used.
The former applies in the one exceptional step of the stopped grid.
-/

noncomputable section
open Filter Set Topology
namespace LSV.NormalStep

lemma second_global {z : ℂ} (hz : ‖Complex.exp z‖ ≤ 1) :
    ‖Complex.exp z - 1 - z‖ ≤ 3 * ‖z‖ ^ 2 := by
  by_cases h : ‖z‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_sub_id_le h).trans (by nlinarith [sq_nonneg ‖z‖])
  · have h' := le_of_not_ge h
    have h1 := norm_sub_le (Complex.exp z) 1
    rw [norm_one] at h1
    exact (norm_sub_le _ _).trans (by nlinarith [sq_nonneg (‖z‖ - 1)])

def rem (z : ℂ) := Complex.exp z - 1 - z - z^2/2

lemma rem_sq {z : ℂ} (hz : ‖Complex.exp z‖ ≤ 1) :
    ‖rem z‖ ≤ 4 * ‖z‖^2 := by
  unfold rem
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_pow, Complex.norm_ofNat]
  nlinarith [second_global hz, sq_nonneg ‖z‖]

lemma rem_cube {z : ℂ} (hz : ‖Complex.exp z‖ ≤ 1) :
    ‖rem z‖ ≤ 4 * ‖z‖^3 := by
  by_cases h : ‖z‖ ≤ 1
  · have h' := Complex.exp_bound h (n := 3) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h'
    unfold rem
    rw [show Complex.exp z - 1 - z - z^2/2 =
      Complex.exp z - (1 + z + z^2/2) by ring]
    exact h'.trans (by nlinarith [pow_nonneg (norm_nonneg z) 3])
  · refine (rem_sq hz).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_of_not_ge h) (by decide)) (by norm_num)

def linear (θ : ℝ) : ℂ := (θ:ℂ) * Complex.I
def halfSq (θ : ℝ) : ℂ := (θ:ℂ)^2 / 2

def jumpErr (θ d : ℝ) : ℂ := rem (linear θ * d)
def timeErr (θ h : ℝ) : ℂ := Complex.exp (-halfSq θ * h) - 1 - (-halfSq θ * h)

lemma norm_linear (θ d : ℝ) : ‖linear θ * d‖ = |θ| * |d| := by
  simp [linear]

lemma unit_phase (θ d : ℝ) : ‖Complex.exp (linear θ * d)‖ = 1 := by
  rw [show linear θ * d = ((θ * d : ℝ) : ℂ) * Complex.I by
    unfold linear
    push_cast
    ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma exp_halfSq (θ : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    ‖Complex.exp (-halfSq θ * h)‖ ≤ 1 := by
  rw [show -halfSq θ * h = (((-(θ^2/2) * h : ℝ)) : ℂ) by
    unfold halfSq
    push_cast
    ring, Complex.norm_exp_ofReal]
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity)) hh

lemma jump_sq (θ d : ℝ) :
    ‖jumpErr θ d‖ ≤ 4 * θ^2 * d^2 := by
  have h := rem_sq (unit_phase θ d).le
  rwa [norm_linear, mul_pow, sq_abs, sq_abs, ← mul_assoc] at h

lemma jump_cube (θ d : ℝ) {e : ℝ} (hd : |d| ≤ 2 * e) :
    ‖jumpErr θ d‖ ≤ 8 * |θ|^3 * e * d^2 := by
  refine (rem_cube (unit_phase θ d).le).trans ?_
  rw [norm_linear, mul_pow, pow_succ |d| 2, sq_abs]
  calc
    _ ≤ 4 * (|θ|^3 * (d^2 * (2 * e))) := by gcongr
    _ = _ := by ring

lemma time_sq (θ : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    ‖timeErr θ h‖ ≤ 3 * θ^4 * h^2 := by
  refine (second_global (exp_halfSq θ hh)).trans ?_
  unfold halfSq
  rw [norm_mul, norm_neg, norm_div, norm_pow, Complex.norm_ofNat,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, mul_pow, sq_abs]
  nlinarith [show 0 ≤ θ^4 * h^2 by positivity]

end LSV.NormalStep
