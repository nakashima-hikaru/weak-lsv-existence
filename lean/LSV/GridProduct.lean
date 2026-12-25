module

public import LSV.GridReferenceFP
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section

/-!
# §5. Discrete product identity

Time-dependent node values n i t are indexed by natural numbers; the
zero continuation to the left is built into prev. The shifted edge index
k still denotes J_{k-1}. Fluxes include their weights p when applicable.
-/

noncomputable section
open MeasureTheory Set Filter
namespace LSV.BernsteinGrid

def cumul (n : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) := ∑ i ∈ Finset.range k, n i t

lemma cumul_succ (n : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) :
    cumul n (k+1) t = cumul n k t + n k t := Finset.sum_range_succ _ _

lemma cumul_ac {n : ℕ → ℝ → ℝ} {a b : ℝ} (k : ℕ)
    (ha : ∀ i < k, AbsolutelyContinuousOnInterval (n i) a b) :
    AbsolutelyContinuousOnInterval (cumul n k) a b := by
  induction k with
  | zero =>
    rw [show cumul n 0 = fun _ ↦ 0 by funext t; simp [cumul]]
    exact (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  | succ k ih =>
    rw [show cumul n (k+1) = cumul n k + n k from funext (cumul_succ n k)]
    exact (ih (fun i hi ↦ ha i (by omega))).add (ha k (by omega))

lemma cumul_deriv {n : ℕ → ℝ → ℝ} {t : ℝ} {j : ℕ → ℝ} (k : ℕ)
    (h0 : j 0 = 0) (hd : ∀ i < k, HasDerivAt (n i) (j (i+1) - j i) t) :
    HasDerivAt (cumul n k) (j k) t := by
  induction k with
  | zero =>
    rw [h0]
    rw [show cumul n 0 = fun _ ↦ 0 by funext t; simp [cumul]]
    exact hasDerivAt_const _ _
  | succ k ih =>
    rw [show cumul n (k+1) = cumul n k + n k from funext (cumul_succ n k)]
    simpa using (ih (fun i hi ↦ hd i (by omega))).add (hd k (by omega))

lemma discrete_leibniz (n : ℕ → ℝ → ℝ) (k N : ℕ) (t : ℝ) (f : ℕ → ℝ) :
    N * (cumul n (k+1) t * f k - cumul n k t * prev f k) -
      cumul n k t * (N * (f k - prev f k)) = (N:ℝ) * n k t * f k := by
  rw [cumul_succ]
  ring

theorem gridproduct {n : ℕ → ℝ → ℝ} {t : ℝ} {f h : ℕ → ℝ} (k N : ℕ)
    (h0 : edge N f h 0 = 0)
    (hd : ∀ i < k, HasDerivAt (n i) (edge N f h (i+1) - edge N f h i) t) :
    HasDerivAt (cumul n k) (N * (f k - prev f k) + h k) t ∧
    (N:ℝ) * n k t * f k =
      N * (cumul n (k+1) t * f k - cumul n k t * prev f k) -
      1/2 * deriv (fun s ↦ cumul n k s ^ 2) t + cumul n k t * h k := by
  have hu := cumul_deriv k h0 hd
  refine ⟨hu, ?_⟩
  rw [show (fun s ↦ cumul n k s ^ 2) = cumul n k * cumul n k
    by funext; simp [pow_two], (hu.mul hu).deriv, ← discrete_leibniz n k N t f]
  unfold edge
  ring

/-- Cancellation of the spatial difference through the right endpoint,
using the vanishing of F_N. -/
lemma flux_sum (n : ℕ → ℝ → ℝ) (f : ℕ → ℝ) (t : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (N+1),
       (cumul n (k+1) t * f k - cumul n k t * prev f k) =
       cumul n (N+1) t * f N := by
  induction N with
  | zero => simp [prev]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, show prev f (N+1) = f N by simp [prev]]
    ring

lemma gridproduct_sum {n : ℕ → ℝ → ℝ} {t : ℝ} {f h : ℕ → ℝ} {N : ℕ}
    (hf : f N = 0) (h0 : edge N f h 0 = 0)
    (hd : ∀ i < N, HasDerivAt (n i) (edge N f h (i+1) - edge N f h i) t) :
    N * (∑ k ∈ Finset.range (N+1), n k t * f k) =
      -(1/2:ℝ) * (∑ k ∈ Finset.range (N+1), deriv (fun s ↦ cumul n k s ^ 2) t) +
        ∑ k ∈ Finset.range (N+1), cumul n k t * h k := by
  rw [Finset.mul_sum]
  have hsum := Finset.sum_congr (s₁ := Finset.range (N+1)) rfl
    (fun k hk ↦ (gridproduct k N h0
      (n := n) (t := t) (fun i hi ↦ hd i (by have := Finset.mem_range.1 hk; omega))).2)
  simp only [mul_assoc (N:ℝ) (n _ t)] at hsum
  rw [hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, flux_sum, hf]
  ring

end LSV.BernsteinGrid
