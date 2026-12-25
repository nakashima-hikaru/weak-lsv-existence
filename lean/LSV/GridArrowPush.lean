module

public import LSV.GridArrows

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
namespace LSV.BernsteinGrid.Block
open Arrows
variable {ι : Type*} [Fintype ι] {N : ℕ} (B : Block ι N)

/-! # Projection of the marked proposal intensity.
Tests see the exact generator, not a time-frozen approximation. -/

theorem project (i : ι) (t : ℝ) (k : Node N) (F : Arrow N → ℝ)
    (h : ∀ l : Node N, l ≠ k → ∀ b : Bool, F (t,l,b) = 0) :
    (B.marks i).push F t = B.plus k i t * F (t,k,true) + B.minus k i t * F (t,k,false) := by
  rw [Marks.push,Fintype.sum_prod_type,Finset.sum_eq_single k]
  · rw [Fintype.sum_bool];rfl
  · intro l _ hl
    exact Finset.sum_eq_zero (fun b _ ↦ by rw [h l hl b,mul_zero])
  · simp

theorem effective_up (i : ι) (t : ℝ) (k : Node N) (f : ℝ → ℝ) :
    B.plus k i t * f (delta (t,k,true) k) = B.plus k i t * f (N:ℝ)⁻¹ := by
  by_cases hk : k.val < N
  · simp [delta,update,up_move k hk]
  · have he : k = Fin.last N := Fin.ext (by simp; omega)
    rw [he,(B.outward_zero i t).2,zero_mul,zero_mul]

theorem effective_down (i : ι) (t : ℝ) (k : Node N) (f : ℝ → ℝ) :
    B.minus k i t * f (delta (t,k,false) k) = B.minus k i t * f (-(N:ℝ)⁻¹) := by
  by_cases hk : 0 < k.val
  · simp [delta,update,down_move k hk]
  · have he : k = 0 := Fin.ext (by change k.val = 0; omega)
    rw [he,(B.outward_zero i t).1,zero_mul,zero_mul]

theorem push_change (i : ι) (t : ℝ) (k : Node N) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (B.marks i).push (fun e ↦ f (delta e k)) t =
      B.plus k i t * f (N:ℝ)⁻¹ + B.minus k i t * f (-(N:ℝ)⁻¹) := by
  rw [B.project i t k _ (by intro l hl b; simp [delta,update,hl,hf])]
  exact congrArg₂ (· + ·) (B.effective_up i t k f) (B.effective_down i t k f)

theorem push_drift (i : ι) (t : ℝ) (k : Node N) :
    (B.marks i).push (fun e ↦ delta e k) t = - B.speed k i t := by
  change (B.marks i).push (fun e ↦ id (delta e k)) t = _
  rw [B.push_change i t k id rfl, ← (B.characteristics k i t).1]
  simp only [id];ring

theorem push_bracket (i : ι) (t : ℝ) (k : Node N) :
    (B.marks i).push (fun e ↦ (delta e k)^2) t = B.quad k i t := by
  rw [B.push_change i t k (fun z ↦ z^2) (by norm_num), ← (B.characteristics k i t).2.1]
  ring

theorem push_generator (i : ι) (t : ℝ) (k l : Node N) :
    (B.marks i).push (fun e ↦ single k (update e l) - single k l) t =
      B.generator i t k l := by
  rw [B.project i t l _ (by intro z hz b; simp [update,hz]), generator]
  have up : B.plus l i t * (single k (update (t,l,true) l) - single k l) =
      B.plus l i t * (single k (l.val+1) - single k l) := by
    by_cases hl : l.val < N
    · simp [update,toNode,min_eq_left (show l.val+1 ≤ N from hl)]
    · have he : l = Fin.last N := Fin.ext (by simp;omega)
      simp [he,(B.outward_zero i t).2]
  rw [up]
  simp [update,toNode]

theorem push_eq (i : ι) (t : ℝ) {F H : Arrow N → ℝ}
    (he : ∀ m, F (t,m) = H (t,m)) :
    (B.marks i).push F t = (B.marks i).push H t :=
  Finset.sum_congr rfl (by intro m _;rw [he])

end LSV.BernsteinGrid.Block
