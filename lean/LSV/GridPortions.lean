module

public import LSV.SegmentPortionMart
public import LSV.SegmentAccumulate

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval
namespace LSV.BernsteinGrid
open Glue Block
variable {Z E ι : Type} [MeasurableSpace Z] [MeasurableSpace E]
  [MeasurableSpace ι] [Fintype ι] [MeasurableSingletonClass ι] {N : ℕ}
namespace Plan
variable (A : Plan Z E ι N)

variable (d : ℕ → I)

def partM (n : ℕ) := A.policy.portion d n (fun r ↦ (A.block n).Mrow r.2 r.1)
def partC (n : ℕ) := A.policy.portion d n (fun r ↦ (A.block n).cost r.2 r.1)

theorem part_square (hE : ∀ k, A.edge k = (d k:ℝ))
    (hs : ∀ i j, i < j → j ≤ A.schedule.steps → d i < d j) {n : ℕ} (hn : n < A.schedule.steps) :
    Glue.SquarePieces (A.partM d n) (A.partC d n) (A.policy.delayed d) A.ΩP := by
  let B := A.block n
  have he : (d n:ℝ) = B.s := (hE n).symm
  constructor
  · refine A.policy.portion_mart hn (A.family n) hs (fun r ↦ B.Mrow_mart r.2 r.1) ?_
    intro r
    rw [he]
    exact B.Mrow_start _ _
  · let g := fun (r : Node N × ι) (t : ℝ) (ω : Cloud N) ↦
      B.Mrow r.2 r.1 t ω ^ 2 - B.cost r.2 r.1 t ω
    have hz (r : Node N × ι) : ∀ᵐ ω ∂B.law r.2, g r (d n) ω = 0 := by
      rw [he]
      filter_upwards [B.Mrow_start r.2 r.1] with ω hω
      simp [g,hω,B.cost_eq _ _ ω B.le]
    convert A.policy.portion_mart (f:=g) hn (A.family n) hs
      (fun r ↦ B.Mrow_bracket r.2 r.1) hz using 1
    funext t ω
    unfold partM partC Policy.portion
    split <;> simp [g,B]
  · intro t
    let g := fun (r : Node N × ι) (t : ℝ) (ω : Cloud N) ↦ B.Mrow r.2 r.1 t ω ^ 2
    convert A.policy.portion_int (f:=g) (d:=d) hn (A.family n)
      (fun r t ↦ (B.Mrow_meas _ _ t).pow_const 2) (fun r t ↦ B.Mrow_sq_int _ _ t) t using 1
    funext ω
    unfold partM Policy.portion
    split <;> simp [g,B]

end Plan
end LSV.BernsteinGrid
