module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Algebra.BigOperators.Fin

/-!
# Deterministic Partition Sums, Taylor Remainders, and Vanishing-Oscillation Bounds

Purely deterministic finite-grid algebraic identities, uniform dyadic partitions, oscillation
bounds, compact-interval second-order Taylor remainders, and weighted-sum limit invariance
underlying Föllmer's pathwise Itô calculus:

1. **Symmetric covariation and left Riemann–Itô sums (`covariationSum`, `leftItoSum`)**:
   bilinearity, polarization, discrete Kunita–Watanabe / Cauchy–Schwarz bounds, discrete
   integration-by-parts product telescoping, and the quadratic self-sum identity.
2. **Uniform dyadic grids and partition oscillation bounds (`uniformGrid`, `sum_straddle_le`,
   `exists_max_sq_oscillation`)**: explicit dyadic partitions `i * T / 2 ^ n` of `[0, T]`,
   single-interval straddle bounds on monotone partitions, and vanishing maximum squared
   oscillation of continuous functions along vanishing-mesh grids.
3. **Second-order Taylor remainders and vanishing-oscillation weighted sums**: compact-interval
   `C²(ℝ)` and space-time `C²(ℝ × ℝ)` increment bounds, and limit invariance of nonnegative
   weighted sums under uniformly vanishing perturbations.

## Main declarations

* `ProbabilityTheory.covariationSum`, `ProbabilityTheory.leftItoSum`,
  `ProbabilityTheory.uniformGrid`, `ProbabilityTheory.leftItoSum_self`,
  `ProbabilityTheory.mul_sub_mul_eq_leftItoSum_add_covariationSum`,
  `ProbabilityTheory.exists_nontrivial_partitionSums_witness`.
* `ProbabilityTheory.sum_straddle_le`, `ProbabilityTheory.exists_max_sq_oscillation`.
* `ProbabilityTheory.exists_pos_taylor_second_order_bound_on_Icc`,
  `ProbabilityTheory.exists_pos_spacetime_taylor_bound_on_Icc`,
  `ProbabilityTheory.tendsto_sum_add_mul_of_vanishing_oscillation`.
-/

public section

open Filter Set Finset
open scoped Topology

namespace ProbabilityTheory

/-! ### Deterministic partition sums and symmetric covariation sums -/

section PartitionSums

variable {ι : Type*} {n : ℕ}

/-- Symmetric discrete covariation sum of `X` and `Y` along a finite grid `τ : Fin (n + 1) → ι`. -/
def covariationSum (X Y : ι → ℝ) (τ : Fin (n + 1) → ι) : ℝ :=
  ∑ i : Fin n, (X (τ i.succ) - X (τ i.castSucc)) * (Y (τ i.succ) - Y (τ i.castSucc))

/-- Definitional expansion of `covariationSum X Y τ` as a sum of increment products. -/
theorem covariationSum_def (X Y : ι → ℝ) (τ : Fin (n + 1) → ι) :
    covariationSum X Y τ =
      ∑ i : Fin n, (X (τ i.succ) - X (τ i.castSucc)) * (Y (τ i.succ) - Y (τ i.castSucc)) := by rfl

/-- On a degenerate one-point grid `τ : Fin 1 → ι`, `covariationSum X Y τ` equals `0`. -/
@[simp, grind =] theorem covariationSum_zero (X Y : ι → ℝ) (τ : Fin 1 → ι) :
    covariationSum X Y τ = 0 := by simp [covariationSum_def]

/-- Discrete covariation sums are symmetric in their two trajectory arguments. -/
theorem covariationSum_comm (X Y : ι → ℝ) (τ : Fin (n + 1) → ι) :
    covariationSum X Y τ = covariationSum Y X τ := by
  rw [covariationSum_def, covariationSum_def]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- `covariationSum` is additive in its first trajectory argument. -/
@[simp] theorem covariationSum_add_left (X₁ X₂ Y : ι → ℝ) (τ : Fin (n + 1) → ι) :
    covariationSum (X₁ + X₂) Y τ = covariationSum X₁ Y τ + covariationSum X₂ Y τ := by
  rw [covariationSum_def, covariationSum_def, covariationSum_def, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring

/-- `covariationSum` is additive in its second trajectory argument. -/
@[simp] theorem covariationSum_add_right (X Y₁ Y₂ : ι → ℝ) (τ : Fin (n + 1) → ι) :
    covariationSum X (Y₁ + Y₂) τ = covariationSum X Y₁ τ + covariationSum X Y₂ τ := by
  rw [covariationSum_comm, covariationSum_add_left, covariationSum_comm Y₁, covariationSum_comm Y₂]

/-- `covariationSum` is homogeneous under scalar multiplication in its first argument. -/
@[simp] theorem covariationSum_smul_left (c : ℝ) (X Y : ι → ℝ) (τ : Fin (n + 1) → ι) :
    covariationSum (c • X) Y τ = c * covariationSum X Y τ := by
  rw [covariationSum_def, covariationSum_def, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- `covariationSum` is homogeneous under scalar multiplication in its second argument. -/
@[simp] theorem covariationSum_smul_right (c : ℝ) (X Y : ι → ℝ) (τ : Fin (n + 1) → ι) :
    covariationSum X (c • Y) τ = c * covariationSum X Y τ := by
  rw [covariationSum_comm, covariationSum_smul_left, covariationSum_comm]

/-- Negating the first trajectory argument negates `covariationSum`. -/
@[simp] theorem covariationSum_neg_left (X Y : ι → ℝ) (τ : Fin (n + 1) → ι) :
    covariationSum (-X) Y τ = -covariationSum X Y τ := by
  simpa using covariationSum_smul_left (-1) X Y τ

/-- Negating the second trajectory argument negates `covariationSum`. -/
@[simp] theorem covariationSum_neg_right (X Y : ι → ℝ) (τ : Fin (n + 1) → ι) :
    covariationSum X (-Y) τ = -covariationSum X Y τ := by
  simpa using covariationSum_smul_right (-1) X Y τ

/-- `covariationSum` distributes over subtraction in its first trajectory argument. -/
@[simp] theorem covariationSum_sub_left (X₁ X₂ Y : ι → ℝ) (τ : Fin (n + 1) → ι) :
    covariationSum (X₁ - X₂) Y τ = covariationSum X₁ Y τ - covariationSum X₂ Y τ := by
  rw [sub_eq_add_neg, covariationSum_add_left, covariationSum_neg_left, ← sub_eq_add_neg]

/-- `covariationSum` distributes over subtraction in its second trajectory argument. -/
@[simp] theorem covariationSum_sub_right (X Y₁ Y₂ : ι → ℝ) (τ : Fin (n + 1) → ι) :
    covariationSum X (Y₁ - Y₂) τ = covariationSum X Y₁ τ - covariationSum X Y₂ τ := by
  rw [sub_eq_add_neg, covariationSum_add_right, covariationSum_neg_right, ← sub_eq_add_neg]

/-- Diagonal covariation sum equals the sum of squared increments along `τ`. -/
theorem covariationSum_self (X : ι → ℝ) (τ : Fin (n + 1) → ι) :
    covariationSum X X τ = ∑ i : Fin n, (X (τ i.succ) - X (τ i.castSucc)) ^ 2 := by
  rw [covariationSum_def]; exact sum_congr rfl fun _ _ ↦ (sq _).symm

/-- Diagonal covariation sums are nonnegative. -/
theorem covariationSum_self_nonneg (X : ι → ℝ) (τ : Fin (n + 1) → ι) :
    0 ≤ covariationSum X X τ := by
  rw [covariationSum_self]; exact sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Polarization identity expressing `covariationSum X Y τ` through diagonal quadratic sums. -/
theorem covariationSum_eq_polarization (X Y : ι → ℝ) (τ : Fin (n + 1) → ι) :
    covariationSum X Y τ =
      (covariationSum (X + Y) (X + Y) τ - covariationSum (X - Y) (X - Y) τ) / 4 := by
  simp only [covariationSum_add_left, covariationSum_add_right,
    covariationSum_sub_left, covariationSum_sub_right, covariationSum_comm Y X]; ring

/-- Discrete Kunita–Watanabe / Cauchy–Schwarz inequality for absolute increment products. -/
theorem sq_sum_abs_mul_le_covariationSum (X Y : ι → ℝ) (τ : Fin (n + 1) → ι) :
    (∑ i : Fin n, |X (τ i.succ) - X (τ i.castSucc)| * |Y (τ i.succ) - Y (τ i.castSucc)|) ^ 2 ≤
      covariationSum X X τ * covariationSum Y Y τ := by
  rw [covariationSum_self, covariationSum_self]
  simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun i : Fin n ↦ |X (τ i.succ) - X (τ i.castSucc)|)
    (fun i : Fin n ↦ |Y (τ i.succ) - Y (τ i.castSucc)|)

/-- Squared discrete covariation sum is bounded by the product of diagonal quadratic sums. -/
theorem sq_covariationSum_le (X Y : ι → ℝ) (τ : Fin (n + 1) → ι) :
    covariationSum X Y τ ^ 2 ≤ covariationSum X X τ * covariationSum Y Y τ := by
  have hnn : 0 ≤ ∑ i : Fin n,
      |X (τ i.succ) - X (τ i.castSucc)| * |Y (τ i.succ) - Y (τ i.castSucc)| :=
    sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have habs : |covariationSum X Y τ| ≤ ∑ i : Fin n,
      |X (τ i.succ) - X (τ i.castSucc)| * |Y (τ i.succ) - Y (τ i.castSucc)| := by
    rw [covariationSum_def]
    exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ ↦ abs_mul _ _)
  exact (sq_le_sq.mpr (habs.trans_eq (abs_of_nonneg hnn).symm)).trans
    (sq_sum_abs_mul_le_covariationSum X Y τ)

/-- Left-endpoint Riemann–Itô sum of an integrand `g` against `X` along `τ : Fin (n + 1) → ι`. -/
def leftItoSum (g X : ι → ℝ) (τ : Fin (n + 1) → ι) : ℝ :=
  ∑ i : Fin n, g (τ i.castSucc) * (X (τ i.succ) - X (τ i.castSucc))

/-- Definitional expansion of `leftItoSum g X τ` as a sum of left-endpoint weighted increments. -/
theorem leftItoSum_def (g X : ι → ℝ) (τ : Fin (n + 1) → ι) :
    leftItoSum g X τ =
      ∑ i : Fin n, g (τ i.castSucc) * (X (τ i.succ) - X (τ i.castSucc)) := by rfl

/-- On a degenerate one-point grid `τ : Fin 1 → ι`, `leftItoSum g X τ` equals `0`. -/
@[simp, grind =] theorem leftItoSum_zero (g X : ι → ℝ) (τ : Fin 1 → ι) :
    leftItoSum g X τ = 0 := by simp [leftItoSum_def]

/-- `leftItoSum` is additive in its integrand argument. -/
@[simp] theorem leftItoSum_add_left (g₁ g₂ X : ι → ℝ) (τ : Fin (n + 1) → ι) :
    leftItoSum (g₁ + g₂) X τ = leftItoSum g₁ X τ + leftItoSum g₂ X τ := by
  rw [leftItoSum_def, leftItoSum_def, leftItoSum_def, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring

/-- `leftItoSum` is homogeneous under scalar multiplication in its integrand argument. -/
@[simp] theorem leftItoSum_smul_left (c : ℝ) (g X : ι → ℝ) (τ : Fin (n + 1) → ι) :
    leftItoSum (c • g) X τ = c * leftItoSum g X τ := by
  rw [leftItoSum_def, leftItoSum_def, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Discrete integration-by-parts / product telescoping identity expressing
`X (τ_n) Y (τ_n) - X (τ_0) Y (τ_0)` via `leftItoSum` and `covariationSum`. -/
theorem mul_sub_mul_eq_leftItoSum_add_covariationSum (X Y : ι → ℝ) (τ : Fin (n + 1) → ι) :
    X (τ (Fin.last n)) * Y (τ (Fin.last n)) - X (τ 0) * Y (τ 0) =
      leftItoSum X Y τ + leftItoSum Y X τ + covariationSum X Y τ := by
  rw [← Fin.sum_univ_succ_sub_castSucc (fun i : Fin (n + 1) ↦ X (τ i) * Y (τ i)),
    leftItoSum_def, leftItoSum_def, covariationSum_def, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Discrete quadratic Itô identity expressing `leftItoSum X X τ` via `covariationSum X X τ`. -/
theorem leftItoSum_self (X : ι → ℝ) (τ : Fin (n + 1) → ι) :
    leftItoSum X X τ =
      (X (τ (Fin.last n)) ^ 2 - X (τ 0) ^ 2 - covariationSum X X τ) / 2 := by
  linarith [mul_sub_mul_eq_leftItoSum_add_covariationSum X X τ,
    sq (X (τ (Fin.last n))), sq (X (τ 0))]

end PartitionSums

/-! ### Uniform dyadic grids and partition oscillation bounds -/

section UniformGridAndOscillation

/-- Dyadic uniform `(2 ^ n + 1)`-point partition `i * T / 2 ^ n` of `[0, T]` at level `n : ℕ`. -/
noncomputable def uniformGrid (T : ℝ) (n : ℕ) (i : Fin (2 ^ n + 1)) : ℝ :=
  (i : ℝ) * T / (2 ^ n : ℝ)

/-- Definitional formula for `uniformGrid T n` as a function on `Fin (2 ^ n + 1)`. -/
theorem uniformGrid_def (T : ℝ) (n : ℕ) :
    uniformGrid T n = fun i : Fin (2 ^ n + 1) ↦ (i : ℝ) * T / (2 ^ n : ℝ) := by rfl

/-- Pointwise evaluation of the dyadic partition node `uniformGrid T n i`. -/
@[simp, grind =] theorem uniformGrid_apply (T : ℝ) (n : ℕ) (i : Fin (2 ^ n + 1)) :
    uniformGrid T n i = (i : ℝ) * T / (2 ^ n : ℝ) := by rfl

/-- On `[0, 0]`, every node of `uniformGrid 0 n` equals `0`. -/
theorem uniformGrid_zero_left (n : ℕ) (i : Fin (2 ^ n + 1)) :
    uniformGrid 0 n i = 0 := by simp

/-- The initial node of `uniformGrid T n` equals `0`. -/
theorem uniformGrid_zero_index (T : ℝ) (n : ℕ) :
    uniformGrid T n 0 = 0 := by simp

/-- The terminal node of `uniformGrid T n` equals `T`. -/
theorem uniformGrid_last (T : ℝ) (n : ℕ) :
    uniformGrid T n (Fin.last (2 ^ n)) = T := by simp

/-- For `0 ≤ T`, the dyadic partition `uniformGrid T n` is monotone. -/
theorem monotone_uniformGrid {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    Monotone (uniformGrid T n) := fun i j hij ↦ by
  rw [uniformGrid_apply, uniformGrid_apply]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hT) (by positivity)

/-- Consecutive nodes of `uniformGrid T n` have uniform spacing `T / 2 ^ n`. -/
theorem uniformGrid_succ_sub_castSucc (T : ℝ) (n : ℕ) (i : Fin (2 ^ n)) :
    uniformGrid T n i.succ - uniformGrid T n i.castSucc = T / (2 ^ n : ℝ) := by
  simp only [uniformGrid_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring

/-- At most one interval `[τ i, τ (i + 1))` of a monotone partition `τ` straddles any point `u`,
so any weighted sum restricted to straddling intervals with weights in `[0, B]` is at most `B`. -/
theorem sum_straddle_le {N : ℕ} {τ : Fin (N + 1) → ℝ} (hτ : Monotone τ)
    {w : Fin N → ℝ} {B : ℝ} (hB : 0 ≤ B) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ B) (u : ℝ) :
    ∑ i : Fin N, (if τ i.castSucc ≤ u ∧ u < τ i.succ then w i else 0) ≤ B := by
  classical
  let S := univ.filter (fun i : Fin N ↦ τ i.castSucc ≤ u ∧ u < τ i.succ)
  have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
    simp only [S, mem_filter] at hi hj; by_contra hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith [hτ (Fin.succ_le_castSucc_iff.mpr hlt), hi.2.2, hj.2.1]
    · linarith [hτ (Fin.succ_le_castSucc_iff.mpr hgt), hj.2.2, hi.2.1]
  rw [← sum_filter]
  exact (sum_le_sum fun i _ ↦ (hw i).2).trans
    (by simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : (S.card : ℝ) ≤ 1) hB)

/-- For a continuous trajectory `X` on `[a, b]` and a vanishing-mesh monotone partition family `τ`
of `[a, b]`, there exists a nonnegative sequence `B k → 0` bounding every squared increment
`(X (τ k i.succ) - X (τ k i.castSucc)) ^ 2`. -/
theorem exists_max_sq_oscillation {X : ℝ → ℝ} {a b : ℝ}
    (hX_cont : ContinuousOn X (Icc a b)) {κ : Type*} {l : Filter κ} {N : κ → ℕ}
    {τ : ∀ k, Fin (N k + 1) → ℝ} (hτ_mono : ∀ k, Monotone (τ k))
    (hτ_zero : ∀ k, τ k 0 = a) (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    ∃ B : κ → ℝ, (∀ k, 0 ≤ B k) ∧
      (∀ k (i : Fin (N k)), (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 ≤ B k) ∧
      Tendsto B l (𝓝 0) := by
  classical
  have hmem (k : κ) (j : Fin (N k + 1)) : τ k j ∈ Icc a b :=
    ⟨hτ_zero k ▸ hτ_mono k (Fin.zero_le j), hτ_last k ▸ hτ_mono k (Fin.le_last j)⟩
  let B : κ → ℝ := fun k ↦ if hN : 0 < N k then
    univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      (fun i : Fin (N k) ↦ (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2) else 0
  have hB_nn (k : κ) : 0 ≤ B k := by
    dsimp only [B]; split_ifs with hN
    · exact (sq_nonneg _).trans (le_sup' (fun i : Fin (N k) ↦
        (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2) (Finset.mem_univ ⟨0, hN⟩))
    · exact le_rfl
  refine ⟨B, hB_nn, fun k i ↦ ?_, ?_⟩
  · have hN : 0 < N k := Nat.zero_lt_of_lt i.isLt
    simpa only [B, hN, ↓reduceDIte] using
      le_sup' (fun i : Fin (N k) ↦ (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2) (Finset.mem_univ i)
  · rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨η, hη, hX_η⟩ := Metric.uniformContinuousOn_iff_le.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hX_cont)
      (Real.sqrt (ε / 2)) (Real.sqrt_pos.mpr (half_pos hε))
    filter_upwards [hδ.eventually (Iio_mem_nhds hη)] with k hk
    have hBk_le : B k ≤ ε / 2 := by
      dsimp only [B]; split_ifs with hN
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        have hdist : dist (τ k i.succ) (τ k i.castSucc) ≤ η := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hτ_mono k (Fin.castSucc_le_succ i)))]
          exact (hmesh k i).trans (le_of_lt hk)
        have hX_le : |X (τ k i.succ) - X (τ k i.castSucc)| ≤ Real.sqrt (ε / 2) := by
          simpa [Real.dist_eq] using hX_η _ (hmem k i.succ) _ (hmem k i.castSucc) hdist
        exact (sq_abs _).symm.trans_le
          ((pow_le_pow_left₀ (abs_nonneg _) hX_le 2).trans_eq (Real.sq_sqrt (half_pos hε).le))
      · exact (half_pos hε).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hB_nn k)]; linarith

end UniformGridAndOscillation

/-! ### Second-order Taylor remainder and vanishing-oscillation weighted sum lemma -/

section TaylorAndWeightedSums

private lemma second_order_lagrange_step {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x y : ℝ}
    (hne : x ≠ y) :
    ∃ ξ ∈ uIoo x y,
      f y - f x - deriv f x * (y - x) - (1 / 2) * deriv (deriv f) x * (y - x) ^ 2 =
        (1 / 2) * (deriv (deriv f) ξ - deriv (deriv f) x) * (y - x) ^ 2 := by
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne
    (hf.contDiffOn : ContDiffOn ℝ ((1 : ℕ) + 1) f (Set.uIcc x y))
  have htaylor : taylorWithinEval f 1 (Set.uIcc x y) x y = f x + deriv f x * (y - x) := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    simp only [zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, pow_one,
      iteratedDerivWithin_one, smul_eq_mul]
    rw [((hf.differentiable two_ne_zero) x).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_uIcc hne x left_mem_uIcc)]; ring
  rw [htaylor] at hrem
  change f y - (f x + deriv f x * (y - x)) =
    iteratedDeriv 2 f ξ * (y - x) ^ 2 / ↑(2 : ℕ).factorial at hrem
  rw [iteratedDeriv_succ, iteratedDeriv_one, show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at hrem
  exact ⟨ξ, hξ, by linarith⟩

private lemma contDiff_deriv_snd {F : ℝ → ℝ → ℝ} {n : ℕ}
    (hF : ContDiff ℝ (n + 1) (Function.uncurry F)) :
    ContDiff ℝ n (Function.uncurry fun t x ↦ deriv (F t) x) := by
  have heq : (Function.uncurry fun t x ↦ deriv (F t) x) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry F) p (0, 1) := by
    ext ⟨t, x⟩
    exact (HasFDerivAt.comp_hasDerivAt x
      ((hF.differentiable (by simp)).differentiableAt (x := (t, x))).hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_const x t) (hasDerivAt_id x))).deriv
  rw [heq]; exact (hF.fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const

private lemma contDiff_deriv_fst {F : ℝ → ℝ → ℝ} {n : ℕ}
    (hF : ContDiff ℝ (n + 1) (Function.uncurry F)) :
    ContDiff ℝ n (Function.uncurry fun t x ↦ deriv (fun u ↦ F u x) t) := by
  have hswap : ContDiff ℝ (n + 1) (Function.uncurry fun x t ↦ F t x) :=
    hF.comp (contDiff_snd.prodMk contDiff_fst)
  have hc := (contDiff_deriv_snd hswap).comp (contDiff_snd.prodMk contDiff_fst)
  have heq : ((Function.uncurry fun x t ↦ deriv (fun u ↦ F u x) t) ∘ fun p : ℝ × ℝ ↦ (p.2, p.1)) =
      Function.uncurry fun t x ↦ deriv (fun u ↦ F u x) t := by ext ⟨_, _⟩; rfl
  rwa [heq] at hc

/-- Space-time `C²(ℝ × ℝ)` increment expansion bound on a compact rectangle `[a, b] × [c, d]`:
for `ε > 0`, there exists `δ > 0` such that `|s - t| ≤ δ` and `|y - x| ≤ δ` on `[a, b] × [c, d]`
imply `|F s y - F t x - ∂_t F(t, x)(s - t) - ∂_x F(t, x)(y - x) - (1/2) ∂_{xx} F(t, x)(y - x)²|
≤ ε (|s - t| + (y - x)²)`. -/
theorem exists_pos_spacetime_taylor_bound_on_Icc {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 2 (Function.uncurry F)) {a b c d ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ∀ x ∈ Icc c d, ∀ y ∈ Icc c d,
      |s - t| ≤ δ → |y - x| ≤ δ →
      |F s y - F t x - deriv (fun u ↦ F u x) t * (s - t) -
        deriv (F t) x * (y - x) - (1 / 2) * deriv (deriv (F t)) x * (y - x) ^ 2| ≤
        ε * (|s - t| + (y - x) ^ 2) := by
  have hF2 : ContDiff ℝ ((1 : ℕ) + 1) (Function.uncurry F) := hF
  have hK : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ₁, hδ₁, hosc₁⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous (contDiff_deriv_fst hF2).continuous.continuousOn) ε hε
  obtain ⟨δ₂, hδ₂, hosc₂⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous (contDiff_deriv_snd
      (contDiff_deriv_snd hF2 : ContDiff ℝ ((0 : ℕ) + 1) _)).continuous.continuousOn)
    (2 * ε) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht s hs x hx y hy hst hxy ↦ ?_⟩
  have h1 : |F s y - F t y - deriv (fun u ↦ F u x) t * (s - t)| ≤ ε * |s - t| := by
    rcases eq_or_ne t s with rfl | hts
    · simp
    · have hu_diff : Differentiable ℝ (fun v ↦ F v y) :=
        (hF.comp (contDiff_id.prodMk contDiff_const)).differentiable two_ne_zero
      obtain ⟨τ, hτ, hslope⟩ : ∃ τ ∈ uIoo t s,
          deriv (fun v ↦ F v y) τ = (F s y - F t y) / (s - t) := by
        rcases lt_or_gt_of_ne hts with hlt | hgt
        · obtain ⟨τ, hτ, hmvt⟩ := exists_deriv_eq_slope (fun v ↦ F v y) hlt
            hu_diff.continuous.continuousOn hu_diff.differentiableOn
          exact ⟨τ, by simpa [uIoo_of_lt hlt] using hτ, hmvt⟩
        · obtain ⟨τ, hτ, hmvt⟩ := exists_deriv_eq_slope (fun v ↦ F v y) hgt
            hu_diff.continuous.continuousOn hu_diff.differentiableOn
          exact ⟨τ, by simpa [uIoo_of_gt hgt] using hτ, by rw [hmvt]; field_simp; ring⟩
      have hτ_mem : τ ∈ Icc a b :=
        ⟨le_trans (by grind [Set.uIcc]) hτ.1.le, le_trans hτ.2.le (by grind [Set.uIcc])⟩
      have hτt : |τ - t| ≤ δ₁ := by
        have hst₁ : |s - t| ≤ δ₁ := hst.trans (min_le_left _ _)
        rw [uIoo] at hτ; cases le_total t s <;> grind [abs_le]
      have hdist₁ : dist (τ, y) (t, x) ≤ δ₁ := by
        rw [Prod.dist_eq]; exact max_le (by simpa [Real.dist_eq] using hτt)
          (by simpa [Real.dist_eq] using hxy.trans (min_le_left _ _))
      have ho₁ : |deriv (fun u ↦ F u y) τ - deriv (fun u ↦ F u x) t| ≤ ε := by
        simpa [Function.uncurry, Real.dist_eq] using
          hosc₁ (τ, y) ⟨hτ_mem, hy⟩ (t, x) ⟨ht, hx⟩ hdist₁
      rw [show F s y - F t y = deriv (fun v ↦ F v y) τ * (s - t) by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hts.symm)], ← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right ho₁ (abs_nonneg _)
  have h2 : |F t y - F t x - deriv (F t) x * (y - x) -
      (1 / 2) * deriv (deriv (F t)) x * (y - x) ^ 2| ≤ ε * (y - x) ^ 2 := by
    rcases eq_or_ne x y with rfl | hne
    · simp
    · have hFt_c2 : ContDiff ℝ 2 (F t) := hF.comp (contDiff_const.prodMk contDiff_id)
      obtain ⟨ξ, hξ, hdiff⟩ := second_order_lagrange_step hFt_c2 hne
      have hξ_mem : ξ ∈ Icc c d :=
        ⟨le_trans (by grind [Set.uIcc]) hξ.1.le, le_trans hξ.2.le (by grind [Set.uIcc])⟩
      have hξx : |ξ - x| ≤ δ₂ := by
        have hxy₂ : |y - x| ≤ δ₂ := hxy.trans (min_le_right _ _)
        rw [uIoo] at hξ; cases le_total x y <;> grind [abs_le]
      have hdist₂ : dist (t, ξ) (t, x) ≤ δ₂ := by
        rw [Prod.dist_eq]; exact max_le (by simp [hδ₂.le]) (by simpa [Real.dist_eq] using hξx)
      have ho₂ : |deriv (deriv (F t)) ξ - deriv (deriv (F t)) x| ≤ 2 * ε := by
        simpa [Function.uncurry, Real.dist_eq] using
          hosc₂ (t, ξ) ⟨ht, hξ_mem⟩ (t, x) ⟨ht, hx⟩ hdist₂
      rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (sq_nonneg (y - x))]
      nlinarith [sq_nonneg (y - x)]
  have hsplit : F s y - F t x - deriv (fun u ↦ F u x) t * (s - t) -
      deriv (F t) x * (y - x) - (1 / 2) * deriv (deriv (F t)) x * (y - x) ^ 2 =
      (F s y - F t y - deriv (fun u ↦ F u x) t * (s - t)) +
        (F t y - F t x - deriv (F t) x * (y - x) -
          (1 / 2) * deriv (deriv (F t)) x * (y - x) ^ 2) := by ring
  rw [hsplit]; exact (abs_add_le _ _).trans (by linarith)

/-- Compact-interval uniform second-order Taylor remainder bound: for `f : ℝ → ℝ` of class `C²`,
compact `[c, d]`, and `ε > 0`, there exists `δ > 0` such that `|y - x| ≤ δ` on `[c, d]` implies
`|f y - f x - f'(x)(y - x) - (1/2) f''(x)(y - x)²| ≤ ε (y - x)²`. -/
theorem exists_pos_taylor_second_order_bound_on_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {c d ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, |y - x| ≤ δ →
      |f y - f x - deriv f x * (y - x) - (1 / 2) * deriv (deriv f) x * (y - x) ^ 2| ≤
        ε * (y - x) ^ 2 := by
  obtain ⟨δ, hδ, hb⟩ := exists_pos_spacetime_taylor_bound_on_Icc (F := fun _ y ↦ f y)
    (hf.comp contDiff_snd) (a := 0) (b := 0) (c := c) (d := d) hε
  exact ⟨δ, hδ, fun x hx y hy hxy ↦ by
    simpa using hb 0 ⟨le_rfl, le_rfl⟩ 0 ⟨le_rfl, le_rfl⟩ x hx y hy (by simp [hδ.le]) hxy⟩

/-- Vanishing-oscillation weighted sum lemma: if nonnegative weights `w k i ≥ 0` have eventually
bounded total sum along `l`, `∑ i, h (τ k i.castSucc) * w k i → L`, and `r k i` vanishes uniformly
along `l`, then `∑ i, (h (τ k i.castSucc) + r k i) * w k i → L`. -/
theorem tendsto_sum_add_mul_of_vanishing_oscillation {κ ι : Type*} {l : Filter κ} {N : κ → ℕ}
    {τ : ∀ k, Fin (N k + 1) → ι} {h : ι → ℝ} {w r : ∀ k, Fin (N k) → ℝ} {L : ℝ}
    (hw_nonneg : ∀ᶠ k in l, ∀ i, 0 ≤ w k i)
    (hw_bdd : ∃ M : ℝ, ∀ᶠ k in l, ∑ i : Fin (N k), w k i ≤ M)
    (hlim : Tendsto (fun k ↦ ∑ i : Fin (N k), h (τ k i.castSucc) * w k i) l (𝓝 L))
    (hr : ∃ ρ : κ → ℝ, (∀ᶠ k in l, ∀ i, |r k i| ≤ ρ k) ∧ Tendsto ρ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i : Fin (N k), (h (τ k i.castSucc) + r k i) * w k i) l (𝓝 L) := by
  obtain ⟨M, hM⟩ := hw_bdd
  obtain ⟨ρ, hρ_le, hρ_lim⟩ := hr
  have herr : Tendsto (fun k ↦ ∑ i : Fin (N k), r k i * w k i) l (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hρ_lim.abs.mul_const (max M 0)) (.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hw_nonneg, hM, hρ_le] with k hwk hMk hρk
    rw [Real.norm_eq_abs]
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)).trans
      ((mul_sum _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left (hMk.trans (le_max_left _ _)) (abs_nonneg _)))
    rw [abs_mul, abs_of_nonneg (hwk i)]
    exact mul_le_mul_of_nonneg_right ((hρk i).trans (le_abs_self _)) (hwk i)
  simpa only [add_mul, sum_add_distrib, add_zero] using hlim.add herr

end TaylorAndWeightedSums

/-- **Deterministic `[Nontrivial]` non-vacuity and separation witness for `covariationSum`,
`leftItoSum`, and `uniformGrid`**: on the nontrivial domain `ℝ` along `uniformGrid 1 1`
(`0, 1/2, 1`), the trajectories `X(t) = t` and `Y(t) = 1 - |2 t - 1|` satisfy
`covariationSum X X (uniformGrid 1 1) = 1 / 2`, `covariationSum Y Y (uniformGrid 1 1) = 2`,
`covariationSum X Y (uniformGrid 1 1) = 0`, and `leftItoSum X X (uniformGrid 1 1) = 1 / 4`. -/
theorem exists_nontrivial_partitionSums_witness :
    Nontrivial ℝ ∧
      ∃ X Y : ℝ → ℝ,
        covariationSum X X (uniformGrid 1 1) = 1 / 2 ∧
        covariationSum Y Y (uniformGrid 1 1) = 2 ∧
        covariationSum X Y (uniformGrid 1 1) = 0 ∧
        leftItoSum X X (uniformGrid 1 1) = 1 / 4 := by
  have hsum (f : Fin (2 ^ 1) → ℝ) : ∑ i : Fin (2 ^ 1), f i = f 0 + f 1 :=
    Fin.sum_univ_two (f := f)
  refine ⟨inferInstance, fun t ↦ t, fun t ↦ 1 - |2 * t - 1|, ?_, ?_, ?_, ?_⟩
  · rw [covariationSum_def, hsum]; norm_num
  · rw [covariationSum_def, hsum]; norm_num
  · rw [covariationSum_def, hsum]; norm_num
  · rw [leftItoSum_def, hsum]; norm_num

end ProbabilityTheory

end
