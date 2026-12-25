module

public import LSV.BernsteinDeriv
public import LSV.BernsteinMass
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# §5. Exact mass of each Bernstein basis function

The antiderivative uses the terminal tail at degree n+1. This avoids
normalization by powers of u or 1-u at either endpoint.
-/

noncomputable section
open MeasureTheory Set
namespace LSV.BernsteinGrid

def terminalTail (k i : ℕ) : ℝ := if k < i then 1 else 0

lemma diff_tail (k : ℕ) :
    diff (terminalTail k) = fun i ↦ if i = k then 1 else 0 := by
  funext i
  unfold diff terminalTail
  split_ifs <;> norm_num <;> omega

theorem tail_derivative (n k : ℕ) (u : ℝ) :
    HasDerivAt (fun x ↦ bern (n+1) x (terminalTail k))
      (((n:ℝ)+1) * bin n u k) u := by
  simpa only [diff_tail, bin] using bern_hasDerivAt n (terminalTail k) u

theorem bin_integral {n k : ℕ} (hk : k ≤ n) :
    (∫ u in Ioc (0:ℝ) 1, bin n u k) = 1 / ((n:ℝ)+1) := by
  have hu : IntervalIntegrable (fun u ↦ ((n:ℝ)+1) * bin n u k) volume 0 1 :=
    (continuous_const.mul (bin_continuous n k)).intervalIntegrable 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ tail_derivative n k u) hu
  rw [intervalIntegral.integral_of_le zero_le_one, integral_const_mul,
      bern_eval_right, bern_eval_left] at h
  simp only [terminalTail, ite_eq_left (Nat.lt_succ_of_le hk), Nat.not_lt_zero, ite_false,
    sub_zero] at h
  exact (eq_div_iff (by positivity : ((n:ℝ)+1) ≠ 0)).2 ((mul_comm _ _).trans h)

end LSV.BernsteinGrid
