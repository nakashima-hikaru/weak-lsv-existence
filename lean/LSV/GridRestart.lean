module

public import LSV.GridPlan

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

/-- Starting node as a function of the tape strictly before row n. -/
def restart : ℕ → Book N → Node N
  | 0, u => u.1
  | n+1, u => atNode (restart n u) (u.2 n).1 (A.edge (n+1))

omit [MeasurableSingletonClass ι] in
theorem restart_meas (n : ℕ) : Measurable (A.restart n) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    have h : Measurable (fun x : Cloud N × Node N ↦ atNode x.2 x.1 (A.edge (n+1))) := by
      apply measurable_from_prod_countable_left
      intro k
      exact (atNode_meas k).comp (measurable_id'.prodMk measurable_const)
    exact h.comp ((((measurable_pi_apply n).comp measurable_snd).fst).prodMk ih)

omit [MeasurableSingletonClass ι] in
theorem restart_agree {u w : Book N} {n : ℕ} (h : u.1 = w.1)
    (hs : ∀ l < n, u.2 l = w.2 l) : A.restart n u = A.restart n w := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [restart,restart,ih (fun l hl ↦ hs l (hl.trans n.lt_succ_self)),hs _ n.lt_succ_self]

omit [MeasurableSingletonClass ι] in
theorem restart_erase (d : Segment N) (u : Book N) {l n : ℕ} (h : l ≤ n) :
    A.restart l (erase d n u) = A.restart l u :=
  A.restart_agree rfl fun _ hl ↦ ite_eq_left (hl.trans_le h)

def branch (n : ℕ) (z : E × Book N) := (A.restart n z.2,A.read n z.1)

omit [MeasurableSingletonClass ι] in
theorem branch_meas (n : ℕ) : Measurable (A.branch n) :=
  ((A.restart_meas n).comp measurable_snd).prodMk ((A.readable n).comp measurable_fst)

def birth (n : ℕ) (x : RunSpace Z N) := A.branch n (A.schedule.history n x.1,x.2)

omit [MeasurableSingletonClass ι] in
theorem birth_meas (n : ℕ) : Measurable (A.birth n) :=
  (A.branch_meas n).comp (((A.schedule.history_meas n).comp measurable_fst).prodMk measurable_snd)

def masses (n : ℕ) (P : ProbabilityMeasure (RunSpace Z N)) (k : Node N) (i : ι) :=
  (P : Measure (RunSpace Z N)).real {x | A.birth n x = (k,i)}

omit [MeasurableSingletonClass ι] in
theorem masses_nonneg (n : ℕ) (P : ProbabilityMeasure (RunSpace Z N)) :
    0 ≤ A.masses n P := fun _ _ ↦ measureReal_nonneg

end Plan
end LSV.BernsteinGrid
