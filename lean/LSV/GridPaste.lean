module

public import LSV.GridPortions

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

/-- The two global martingales. In particular `ℱ` does not reveal
an auxiliary row or the future mark of its own active interval. -/
theorem pasted_square (hE : ∀ k, A.edge k = (d k:ℝ))
    (hs : ∀ i j, i < j → j ≤ A.schedule.steps → d i < d j) :
    Glue.SquarePieces
      (fun t ω ↦ ∑ l ∈ Finset.range A.schedule.steps, A.partM d l t ω)
      (fun t ω ↦ ∑ l ∈ Finset.range A.schedule.steps, A.partC d l t ω)
      (A.policy.delayed d) A.ΩP := by
  refine Glue.accumulate d A.schedule.steps hs (fun _ hl ↦ A.part_square d hE hs hl) ?_ ?_
  · exact fun _ _ _ ht ↦ A.policy.portion_off ht
  · exact fun l hl s t hst h ↦ A.policy.portion_fixed (hs l (l+1) l.lt_succ_self hl) hst h

end Plan
end LSV.BernsteinGrid
