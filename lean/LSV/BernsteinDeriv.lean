/-
Link the Bernstein edge representation with the actual derivatives in the
weak forward equation. All statements hold at the endpoints as well.
-/
module

public import LSV.Bernstein
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

noncomputable section
namespace LSV.BernsteinGrid

theorem bern_continuous (n : ℕ) (f : ℕ → ℝ) : Continuous (fun u => bern n u f) := by
  induction n generalizing f with
  | zero => exact continuous_const
  | succ n ih =>
    exact ((continuous_const.sub continuous_id).mul (ih f)).add (continuous_id.mul (ih (shift f)))

theorem bern_hasDerivAt (n : ℕ) (f : ℕ → ℝ) (u : ℝ) :
    HasDerivAt (fun x => bern (n+1) x f) (((n:ℝ)+1)*bern n u (diff f)) u := by
  induction n generalizing f with
  | zero =>
    have h := (((hasDerivAt_id' u).const_sub 1).mul (hasDerivAt_const u (f 0))).add
      ((hasDerivAt_id' u).mul (hasDerivAt_const u (f 1)))
    convert h using 1
    · rfl
    simp [bern,diff]
    ring
  | succ n ih =>
    have h := (((hasDerivAt_id' u).const_sub 1).mul (ih f)).add
      ((hasDerivAt_id' u).mul (ih (shift f)))
    convert h using 1
    · rfl
    rw [bern_diff (n+1),bern_diff n,bern_diff n,Nat.cast_succ]
    simp only [bern]
    ring

theorem bern_deriv (n : ℕ) (f : ℕ → ℝ) :
    deriv (fun x => bern (n+1) x f) = fun x => ((n:ℝ)+1)*bern n x (diff f) :=
  funext fun u => (bern_hasDerivAt n f u).deriv

theorem bern_deriv2 (n : ℕ) (f : ℕ → ℝ) :
    deriv (deriv (fun x => bern (n+2) x f)) =
      fun x => ((n:ℝ)+2)*((n:ℝ)+1)*bern n x (diff (diff f)) := by
  rw [bern_deriv (n+1) f]
  funext u
  rw [((bern_hasDerivAt n (diff f) u).const_mul (((n+1:ℕ):ℝ)+1)).deriv,Nat.cast_succ]
  ring

theorem bern_eval_left (n : ℕ) (f : ℕ → ℝ) : bern n 0 f = f 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bern, ih]

theorem bern_eval_right (n : ℕ) (f : ℕ → ℝ) : bern n 1 f = f n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp [bern, ih, shift]

theorem bin_continuous (n k : ℕ) : Continuous (fun u => bin n u k) :=
  bern_continuous _ _

end LSV.BernsteinGrid
