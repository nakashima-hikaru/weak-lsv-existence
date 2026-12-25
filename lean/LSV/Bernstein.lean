/-
Bernstein basis for the grid of Section 5. Recursive definition avoids endpoint
division. A function outside {0,...,n} plays no role at degree n.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace LSV.BernsteinGrid

def shift (f : ℕ → ℝ) : ℕ → ℝ := fun k => f (k+1)
def diff (f : ℕ → ℝ) (k : ℕ) := f (k+1)-f k

def bern : ℕ → ℝ → (ℕ → ℝ) → ℝ
  | 0, _, f => f 0
  | n+1,u,f => (1-u)*bern n u f + u*bern n u (shift f)

theorem bern_mono {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) {n : ℕ} {f g : ℕ → ℝ}
    (h : ∀ k ≤ n, f k ≤ g k) : bern n u f ≤ bern n u g := by
  induction n generalizing f g with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [bern,bern]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih fun k hk => h k (Nat.le.step hk)) (sub_nonneg.mpr h1))
      (mul_le_mul_of_nonneg_left (ih fun k hk => h (k+1) (Nat.succ_le_succ hk)) h0)

theorem bern_const (n : ℕ) (u c : ℝ) : bern n u (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bern]
    unfold shift
    simp only [ih]
    ring

theorem bern_nonneg {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) {n : ℕ} {f : ℕ → ℝ}
    (h : ∀ k ≤ n, 0 ≤ f k) : 0 ≤ bern n u f :=
  (bern_const n u 0).symm.le.trans (bern_mono h0 h1 h)

theorem bern_add (n : ℕ) (u : ℝ) (f g : ℕ → ℝ) :
    bern n u (fun k => f k + g k) = bern n u f + bern n u g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [bern]
    unfold shift
    simp only [ih]
    ring

theorem bern_sub (n : ℕ) (u : ℝ) (f g : ℕ → ℝ) :
    bern n u (fun k => f k - g k) = bern n u f - bern n u g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [bern]
    unfold shift
    simp only [ih]
    ring

theorem bern_mul (n : ℕ) (u c : ℝ) (f : ℕ → ℝ) :
    bern n u (fun k => c * f k) = c * bern n u f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [bern]
    unfold shift
    simp only [ih]
    ring

theorem bern_diff (n : ℕ) (u : ℝ) (f : ℕ → ℝ) :
    bern n u (diff f) = bern n u (shift f) - bern n u f :=
  bern_sub n u (shift f) f

theorem bern_sum {ι : Type*} (s : Finset ι) (n : ℕ) (u : ℝ) (f : ι → ℕ → ℝ) :
    bern n u (fun k => ∑ i ∈ s, f i k) = ∑ i ∈ s, bern n u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bern_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,bern_add,ih]

def bin (n : ℕ) (u : ℝ) (k : ℕ) : ℝ :=
  bern n u (fun i => if i = k then 1 else 0)

theorem bin_nonneg {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (n k : ℕ) :
    0 ≤ bin n u k := by
  apply bern_nonneg h0 h1
  intro i _
  split <;> norm_num

theorem bern_expand {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (n : ℕ) (f : ℕ → ℝ) :
    bern n u f = ∑ i ∈ Finset.range (n+1), f i * bin n u i := by
  let g : ℕ → ℕ → ℝ := fun i k => f i * (if k = i then 1 else 0)
  have he (k : ℕ) (hk : k ≤ n) : (∑ i ∈ Finset.range (n+1), g i k) = f k := by
    simp [g,eq_comm,Finset.mem_range.mpr (Nat.lt_succ_of_le hk)]
  have hl : bern n u f = bern n u (fun k => ∑ i ∈ Finset.range (n+1), g i k) :=
    le_antisymm (bern_mono h0 h1 fun k hk => (he k hk).symm.le)
      (bern_mono h0 h1 fun k hk => (he k hk).le)
  rw [hl,bern_sum]
  exact Finset.sum_congr rfl fun _ _ => bern_mul _ _ _ _

theorem bin_mass {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), bin n u i) = 1 := by
  simpa using (bern_expand h0 h1 n (fun _ => 1)).symm.trans (bern_const n u 1)

theorem bern_linear (n : ℕ) (u : ℝ) : bern n u (fun k : ℕ => (k:ℝ)) = (n:ℝ)*u := by
  induction n with
  | zero => simp [bern]
  | succ n ih =>
    have h : shift (fun k : ℕ => (k:ℝ)) = fun k : ℕ => (k:ℝ)+1 := by funext k; simp [shift]
    rw [bern,h,bern_add,bern_const,ih,Nat.cast_succ]
    ring

theorem bern_square (n : ℕ) (u : ℝ) :
    bern n u (fun k : ℕ => (k:ℝ)^2) = (n:ℝ)*u*(1-u) + ((n:ℝ)*u)^2 := by
  induction n with
  | zero => simp [bern]
  | succ n ih =>
    have h : shift (fun k : ℕ => (k:ℝ)^2) = fun k : ℕ => (k:ℝ)^2 + 2*(k:ℝ) + 1 := by
      funext k
      rw [shift,Nat.cast_succ]
      ring
    rw [bern,h,bern_add,bern_add,bern_const,bern_mul,bern_linear,ih,Nat.cast_succ]
    ring

theorem bern_variance (n : ℕ) (u : ℝ) :
    bern n u (fun k : ℕ => ((k:ℝ)-(n:ℝ)*u)^2) = (n:ℝ)*u*(1-u) := by
  simp_rw [show (fun k : ℕ => ((k:ℝ)-(n:ℝ)*u)^2) =
      (fun k : ℕ => (k:ℝ)^2 - (2*((n:ℝ)*u))*(k:ℝ) + ((n:ℝ)*u)^2) from by funext;ring]
  rw [bern_add,bern_sub,bern_const,bern_mul,bern_linear,bern_square]
  ring

end LSV.BernsteinGrid
