/-
Equation §6. Positive finite quantizers: clipping followed by downward
rounding at grid 1/(n+1). The error bound charges the tail of the *input*,
not the tail of the moving average.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace LSV.Lag

def size (n : ℕ) : ℝ := n+1

theorem size_ge (n : ℕ) : 1 ≤ size n := le_add_of_nonneg_left (Nat.cast_nonneg _)
theorem size_pos (n : ℕ) : 0 < size n := zero_lt_one.trans_le (size_ge n)

def cell (n : ℕ) (y : ℝ) : ℕ := min ((n+1)^2) (max 1 ⌊size n*y⌋₊)

def rounded (n : ℕ) (y : ℝ) : ℝ := (cell n y:ℝ)/size n

theorem cell_bounds (n : ℕ) (y : ℝ) :
    1 ≤ cell n y ∧ cell n y ≤ (n+1)^2 :=
  ⟨le_min (one_le_pow₀ (Nat.succ_pos _)) (le_max_left _ _),min_le_left _ _⟩

theorem cast_cell (n : ℕ) (y : ℝ) :
    (cell n y:ℝ) = min ((size n)^2) (max 1 (⌊size n*y⌋₊:ℝ)) := by
  simp [cell,Nat.cast_min,Nat.cast_max,size]

theorem rounded_mem (n : ℕ) (y : ℝ) :
    1 / size n ≤ rounded n y ∧ rounded n y ≤ size n := by
  have h := size_pos n
  rw [rounded,div_le_div_iff_of_pos_right h,div_le_iff₀ h,← pow_two]
  constructor
  · exact_mod_cast (cell_bounds n y).1
  · rw [cast_cell]
    exact min_le_left _ _

theorem rounded_pos (n : ℕ) (y : ℝ) : 0 < rounded n y :=
  (div_pos one_pos (size_pos n)).trans_le (rounded_mem n y).1

theorem rounded_one (n : ℕ) : rounded n 1 = 1 := by
  rw [rounded,div_eq_iff (size_pos n).ne',cast_cell,mul_one,one_mul]
  have he : (⌊size n⌋₊:ℝ) = size n := by
    rw [show size n = ((n.succ:ℕ):ℝ) by simp [size],Nat.floor_natCast]
  rw [he,max_eq_right (size_ge n),min_eq_right]
  nlinarith [size_ge n]

theorem rounded_finite (n : ℕ) (y : ℝ) :
    ∃ i : Fin ((n+1)^2), rounded n y = ((i.val:ℝ)+1)/size n := by
  obtain ⟨ha,hb⟩ := cell_bounds n y
  refine ⟨⟨cell n y-1,by omega⟩,?_⟩
  dsimp only [rounded]
  rw [← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel ha]

theorem rounded_error (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    |rounded n y - x| ≤ |y-x| + 1/size n + max (x-size n) 0 := by
  have h := size_pos n
  have hu : rounded n y ≤ max (1/size n) y := by
    rw [rounded,div_le_iff₀ h,cast_cell]
    apply le_trans (min_le_right _ _)
    apply max_le
    · exact (div_le_iff₀ h).mp (le_max_left _ _)
    · by_cases hy : 0 ≤ y
      · exact (Nat.floor_le (mul_nonneg h.le hy)).trans (by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) h.le)
      · have hzero : ⌊size n*y⌋₊ = 0 := Nat.floor_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos h.le (le_of_not_ge hy))
        rw [hzero,Nat.cast_zero]
        exact mul_nonneg (le_trans (div_nonneg zero_le_one h.le) (le_max_left _ _)) h.le
  have hl : min (size n) (y - 1/size n) ≤ rounded n y := by
    rw [rounded,le_div_iff₀ h,cast_cell]
    apply le_min
    · rw [pow_two]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) h.le
    · apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h.le)
      rw [sub_mul,div_mul_cancel₀ _ h.ne',mul_comm]
      exact le_trans (sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le) (le_max_right _ _)
  have h1 := div_nonneg (a := (1:ℝ)) zero_le_one h.le
  have h2 := le_max_right (x-size n) 0
  have h3 := le_max_left (x-size n) 0
  have h4 := abs_nonneg (y-x)
  have h5 := le_abs_self (y-x)
  have h6 := neg_le_abs (y-x)
  apply abs_le.mpr
  constructor
  · rcases min_le_iff.mp hl with hm|hm <;> linarith
  · rcases le_max_iff.mp hu with hm|hm <;> linarith

end LSV.Lag
