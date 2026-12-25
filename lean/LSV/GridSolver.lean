module

public import LSV.GridRestart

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

open scoped Classical

def Matches (n : ℕ) (P : ProbabilityMeasure (RunSpace Z N)) :=
  ∀ k, ∑ i, A.masses n P k i = Q A.q N (A.edge n) k

/-- The alternate vector merely makes the solver total on arbitrary
probability measures. It is never used on the actual run. -/
def startVector (n : ℕ) (P : ProbabilityMeasure (RunSpace Z N)) (k : Node N) (i : ι) :=
  if A.Matches n P then A.masses n P k i
  else if i = A.fallback then Q A.q N (A.edge n) k else 0

omit [MeasurableSingletonClass ι] in
lemma start_nonneg (n : ℕ) (P : ProbabilityMeasure (RunSpace Z N)) :
    0 ≤ A.startVector n P := by
  intro k i
  change 0 ≤ A.startVector n P k i
  unfold startVector
  split
  · exact A.masses_nonneg _ _ _ _
  · split
    · exact (A.positive _ _).le
    · exact le_rfl

omit [MeasurableSingletonClass ι] in
lemma start_column (n : ℕ) (P : ProbabilityMeasure (RunSpace Z N)) :
    ∀ k, ∑ i, A.startVector n P k i = Q A.q N (A.edge n) k := by
  intro k
  by_cases h : A.Matches n P
  · simpa only [startVector, ite_eq_left h] using h k
  · simp [startVector,h]

def solve (n : ℕ) (P : ProbabilityMeasure (RunSpace Z N)) : Block ι N :=
  Block.create A.input (show 0 ≤ A.edge n by rw [← A.zero]; exact A.mono (Nat.zero_le n))
    (A.mono n.le_succ) (A.stop (n+1)) A.hv A.fallback
    (A.start_nonneg n P) (A.start_column n P)

def policy : Coupler Z E ι N where
  schedule := A.schedule
  blank := Classical.arbitrary _
  initial := A.initial
  label := A.branch
  label_meas := A.branch_meas
  solve n P := (A.solve n P).rows A.hκ

def block (n : ℕ) := A.solve n (A.policy.run n)
abbrev ΩP := A.policy.full

theorem family (n : ℕ) : A.policy.family n = (A.block n).rows A.hκ := rfl

omit [MeasurableSingletonClass ι] in
theorem node_row (n : ℕ) (x : RunSpace Z N) :
    (A.policy.row n x).1 = A.restart n x.2 :=
  A.restart_erase A.policy.blank x.2 le_rfl

omit [MeasurableSingletonClass ι] in
theorem label_row (n : ℕ) (x : RunSpace Z N) :
    (A.policy.row n x).2 = A.read n (A.schedule.history n x.1) := rfl

omit [MeasurableSingletonClass ι] in
theorem row_birth (n : ℕ) : A.policy.row n = A.birth n :=
  funext fun x ↦ Prod.ext (A.node_row n x) rfl

omit [MeasurableSingletonClass ι] in
theorem row_next (n : ℕ) (x : RunSpace Z N) :
    (A.policy.row (n+1) x).1 = atNode (A.policy.row n x).1 (x.2.2 n).1 (A.edge (n+1)) := by
  rw [A.node_row,A.node_row,restart]

end Plan
end LSV.BernsteinGrid
