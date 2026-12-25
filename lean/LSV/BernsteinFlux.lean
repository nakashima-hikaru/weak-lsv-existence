module

public import LSV.BernsteinReference

@[expose] public section

/-!
# §5. Recover the reference flux by testing a singleton

Use the shifted edge index k for J_{k-1}; this represents both endpoint
conditions without subtracting one from a natural number at zero.
-/

noncomputable section
open MeasureTheory Set
namespace LSV.BernsteinGrid

def single (k i : ℕ) : ℝ := if i = k then 1 else 0

def prev (g : ℕ → ℝ) (k : ℕ) := if k = 0 then 0 else g (k-1)

lemma focus (g : ℕ → ℝ) {N k : ℕ} (hk : k ≤ N) :
    (∑ j ∈ Finset.range (N+1), g j * single k j) = g k := by
  simp [single, Finset.mem_range.mpr (Nat.lt_succ_of_le hk)]

lemma focus_next (g : ℕ → ℝ) {N k : ℕ} (hk : k ≤ N) :
    (∑ j ∈ Finset.range (N+1), g j * single k (j+1)) = prev g k := by
  cases k with
  | zero => simp [single, prev]
  | succ k =>
    simpa [single, prev] using focus g (show k ≤ N by omega)

lemma focus_prev (g : ℕ → ℝ) {N : ℕ} (h0 : g 0 = 0) (hN : g (N+1) = 0)
    {k : ℕ} (hk : k ≤ N) :
    (∑ j ∈ Finset.range (N+1), g j * single k (j-1)) = g (k+1) := by
  have he (j : ℕ) : g j * single k (j-1) = g j * single (k+1) j := by
    cases j with
    | zero => simp [h0]
    | succ j => simp [single]
  simp_rw [he]
  rcases hk.eq_or_lt with heq|hlt
  · subst k
    simp [single,hN]
  · exact focus g (Nat.succ_le_of_lt hlt)

def edge (N : ℕ) (f h : ℕ → ℝ) (k : ℕ) := N * (f k - prev f k) + h k

lemma edge_divergence {N k : ℕ} (hk : k ≤ N) (f h : ℕ → ℝ)
    (hf₀ : f 0 = 0) (hh₀ : h 0 = 0) (hf₁ : f (N+1) = 0) (hh₁ : h (N+1) = 0) :
    (∑ j ∈ Finset.range (N+1),
      ((N:ℝ) * f j * lap (single k) j - h j * back (single k) j)) =
      edge N f h (k+1) - edge N f h k := by
  have he (j : ℕ) :
      (N:ℝ) * f j * lap (single k) j - h j * back (single k) j =
        (N:ℝ) * (f j * single k (j+1) - 2 * (f j * single k j) +
          f j * single k (j-1)) - (h j * single k j - h j * single k (j-1)) := by
    unfold lap back
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      focus_next f hk, focus f hk, focus_prev f hf₀ hf₁ hk,
      focus h hk, focus_prev h hh₀ hh₁ hk]
  unfold edge
  rw [show prev f (k+1) = f k by simp [prev]]
  ring

variable {L : Measure ℝ} [IsFiniteMeasure L]

def J (L : Measure ℝ) (N : ℕ) := edge N (F L N) (H L N)

lemma H0 (L : Measure ℝ) (N : ℕ) : H L N 0 = 0 := by simp [H]

lemma F0 (L : Measure ℝ) (N : ℕ) : F L N 0 = 0 := by simp [F, H0]

lemma FN (L : Measure ℝ) {N : ℕ} (hN : 0 < N) : F L N N = 0 := by
  simp [F,site, ne_of_gt hN]

lemma Hout (L : Measure ℝ) (N : ℕ) : H L N (N+1) = 0 := by
  simp [H,mass,bin_outside (Nat.lt_succ_self N)]

lemma Fout (L : Measure ℝ) (N : ℕ) : F L N (N+1) = 0 := by simp [F,Hout]

lemma J0 (L : Measure ℝ) (N : ℕ) : J L N 0 = 0 := by simp [J,edge,prev,F0,H0]

lemma JN (L : Measure ℝ) {N : ℕ} (hN : 0 < N) : J L N (N+1) = 0 := by
  simp [J,edge,prev,Fout,Hout,FN L hN]

theorem flux_reference (hL : ∀ᵐ u ∂L, u ∈ Icc (0:ℝ) 1) {N k : ℕ}
    (hN : 2 ≤ N) (hk : k ≤ N) :
    (∫ u, gen (fun x ↦ bin N x k) u ∂L) = J L N (k+1) - J L N k :=
  (reference_weak hL hN (single k)).trans
    (edge_divergence hk (F L N) (H L N) (F0 L N) (H0 L N) (Fout L N) (Hout L N))

end LSV.BernsteinGrid
