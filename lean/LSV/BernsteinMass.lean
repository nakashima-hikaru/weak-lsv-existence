module

public import LSV.Bernstein
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# §5. Agreement of the recursive basis with the manuscript
-/

noncomputable section
namespace LSV.BernsteinGrid

lemma bin_left (n : ℕ) (u : ℝ) : bin (n+1) u 0 = (1-u) * bin n u 0 := by
  unfold bin
  rw [bern]
  have h : shift (fun i : ℕ ↦ if i = 0 then (1:ℝ) else 0) = fun _ ↦ 0 := by
    funext i
    simp [shift]
  rw [h, bern_const, mul_zero, add_zero]

lemma bin_succ (n k : ℕ) (u : ℝ) :
    bin (n+1) u (k+1) = (1-u) * bin n u (k+1) + u * bin n u k := by
  unfold bin
  rw [bern]
  have h : shift (fun i : ℕ ↦ if i = k+1 then (1:ℝ) else 0) =
      fun i ↦ if i = k then 1 else 0 := by
    funext i
    simp [shift]
  rw [h]

theorem bin_formula (n k : ℕ) (u : ℝ) :
    bin n u k = (n.choose k : ℝ) * u^k * (1-u)^(n-k) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [bin, bern]
  | succ n ih =>
    cases k with
    | zero => rw [bin_left, ih]; simp [pow_succ]; ring
    | succ k =>
      rw [bin_succ, ih, ih, Nat.choose_succ_succ, Nat.cast_add,
          Nat.succ_sub_succ_eq_sub]
      rcases le_or_gt (k+1) n with hk|hk
      · have h : n-k = n-(k+1)+1 := by omega
        rw [h,pow_succ,pow_succ]
        ring
      · rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, pow_succ]
        ring

theorem bin_outside {k n : ℕ} (h : n < k) (u : ℝ) : bin n u k = 0 := by
  rw [bin_formula, Nat.choose_eq_zero_of_lt h]
  simp

theorem bin_pos {u : ℝ} (h₀ : 0 < u) (h₁ : u < 1) {n k : ℕ} (hk : k ≤ n) :
    0 < bin n u k := by
  rw [bin_formula]
  have hn : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  exact mul_pos (mul_pos hn (pow_pos h₀ _)) (pow_pos (sub_pos.mpr h₁) _)

theorem bin_le_one {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) (n k : ℕ) :
    bin n u k ≤ 1 := by
  rw [← bern_const n u 1]
  exact bern_mono h₀ h₁ (fun i _ ↦ by split <;> simp)

end LSV.BernsteinGrid
