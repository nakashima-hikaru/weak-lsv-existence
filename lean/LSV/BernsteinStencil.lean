module

public import LSV.BernsteinDeriv
public import LSV.BernsteinMass

@[expose] public section

/-!
# §5. Exact Bernstein test derivatives in the original degree

The coefficients outside 0,…,N need not be specified: the backward
difference at 0 and forward difference at N carry zero prefactors.
-/

noncomputable section
namespace LSV.BernsteinGrid

lemma bern_weight (n : ℕ) (u : ℝ) (f : ℕ → ℝ) :
    bern (n+1) u (fun k : ℕ ↦ (k:ℝ) * f k) =
      ((n:ℝ)+1) * u * bern n u (shift f) := by
  induction n generalizing f with
  | zero => simp [bern, shift]
  | succ n ih =>
    have hs : shift (fun k : ℕ ↦ (k:ℝ) * f k) =
        (fun k : ℕ ↦ (k:ℝ) * shift f k + shift f k) := by
      funext k
      rw [shift, Nat.cast_succ, add_mul, one_mul]
      rfl
    rw [bern, hs, bern_add, ih f, ih (shift f), Nat.cast_succ]
    rw [show bern (n+1) u (shift f) = (1-u)*bern n u (shift f) + u*bern n u (shift (shift f)) by rfl]
    ring

lemma bern_coweight (n : ℕ) (u : ℝ) (f : ℕ → ℝ) :
    bern (n+1) u (fun k : ℕ ↦ ((n:ℝ)+1-k) * f k) =
      ((n:ℝ)+1) * (1-u) * bern n u f := by
  simp only [sub_mul, bern_sub, bern_mul, bern_weight]
  rw [show bern (n+1) u f = (1-u)*bern n u f + u*bern n u (shift f) by rfl]
  ring

def back (f : ℕ → ℝ) (k : ℕ) := f k - f (k-1)
def lap (f : ℕ → ℝ) (k : ℕ) := f (k+1) - 2*f k + f (k-1)

lemma shift_back (f : ℕ → ℝ) : shift (back f) = diff f := by
  funext k
  simp [shift, back, diff]

lemma shift_lap (f : ℕ → ℝ) : shift (lap f) = diff (diff f) := by
  funext k
  simp only [shift, lap, Nat.add_sub_cancel, diff]
  ring

lemma weighted_deriv (n : ℕ) (u : ℝ) (f : ℕ → ℝ) :
    u * deriv (fun x ↦ bern (n+1) x f) u =
      bern (n+1) u (fun k : ℕ ↦ (k:ℝ) * back f k) := by
  rw [bern_deriv, bern_weight, shift_back]
  ring

lemma weighted_deriv2 (n : ℕ) (u : ℝ) (f : ℕ → ℝ) :
    u * (1-u) * deriv (deriv (fun x ↦ bern (n+2) x f)) u =
      bern (n+2) u (fun k : ℕ ↦ (k:ℝ) * (((n:ℝ)+2-k) * lap f k)) := by
  rw [bern_deriv2, bern_weight (n+1)]
  have he : shift (fun k : ℕ ↦ ((n:ℝ)+2-k) * lap f k) =
      fun k : ℕ ↦ ((n:ℝ)+1-k) * diff (diff f) k := by
    funext k
    change ((n:ℝ)+2-((k+1:ℕ):ℝ)) * shift (lap f) k = _
    rw [shift_lap, Nat.cast_succ]
    ring
  rw [he, bern_coweight, Nat.cast_succ]
  ring

/-- The exact reference generator paired against the measure L_t in §5. -/
theorem weak_generator {N : ℕ} (hN : 2 ≤ N) {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1)
    (f : ℕ → ℝ) :
    1/2 * u * (1-u) * deriv (deriv (fun x ↦ bern N x f)) u -
        u * deriv (fun x ↦ bern N x f) u =
      ∑ k ∈ Finset.range (N+1),
        (1/2 * k * ((N:ℝ)-k) * lap f k - k * back f k) * bin N u k := by
  obtain ⟨n,hn⟩ : ∃ n, N = n+2 := ⟨N-2, by omega⟩
  subst N
  have hw := weighted_deriv (n+1) u f
  have hw' := weighted_deriv2 n u f
  rw [show (1/2:ℝ)*u*(1-u) = 1/2*(u*(1-u)) by ring, mul_assoc (1/2:ℝ),
      hw', hw, bern_expand h₀ h₁, bern_expand h₀ h₁, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  push_cast
  ring

end LSV.BernsteinGrid
