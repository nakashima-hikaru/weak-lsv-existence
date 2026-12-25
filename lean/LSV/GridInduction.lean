module

public import LSV.GridBirth
public import Lane_RateUI.BranchMass

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval
namespace LSV.BernsteinGrid
open Glue Block
variable {Z E ι : Type} [MeasurableSpace Z] [MeasurableSpace E]
  [MeasurableSpace ι] [Fintype ι] [MeasurableSingletonClass ι] {N : ℕ}

open RateControl

theorem measurable_assigned {Ω : Type} [MeasurableSpace Ω] {k : Ω → Node N}
    {z : Ω → Cloud N} (hk : Measurable k) (hz : Measurable z) (t : ℝ) :
    Measurable (fun ω ↦ atNode (k ω) (z ω) t) := by
  have h : Measurable (fun p : Cloud N × Node N ↦ atNode p.2 p.1 t) :=
    measurable_from_prod_countable_left fun l ↦
      (atNode_meas l).comp (measurable_id'.prodMk (measurable_const (a:=t)))
  exact h.comp (hz.prodMk hk)

namespace Plan
variable (A : Plan Z E ι N)

/-- The initial column test holds inductively for the actual run, so the
fallback branch of the solver is never selected. -/
theorem matches_all {n : ℕ} (hn : n ≤ A.schedule.steps) : A.Matches n (A.policy.run n) := by
  induction n with
  | zero => exact A.zero_match
  | succ n ih =>
    have hn' : n ≤ A.schedule.steps := n.le_succ.trans hn
    have hm := A.true_inputs hn' (ih hn')
    have ht : A.edge (n+1) ∈ Icc (A.block n).s (A.block n).b :=
      ⟨A.mono n.le_succ,le_rfl⟩
    intro k
    rw [A.sum_eq hn]
    simp_rw [A.row_next n]
    have hr := Branch.row_meas A.policy n
    have hz : Measurable (fun x : RunSpace Z N ↦ (x.2.2 n).1) :=
      (Branch.selected_meas n).fst
    rw [marking_mass A.ΩP (measurable_assigned hr.fst hz _) hr.snd]
    exact (Finset.sum_congr rfl (fun i _ ↦ Branch.transition A.policy
      (show n < A.policy.schedule.steps from hn) (A.family n) hm ht k i)).trans
      ((A.block n).solution.columns _ ht k)

/-- Joint masses at the left edge, under the *final* law after all
segments have been appended. -/
theorem starting_mass {n : ℕ} (hn : n ≤ A.schedule.steps) (k : Node N) (i : ι) :
    A.ΩP.real {ω | A.policy.row n ω = (k,i)} = (A.block n).m k i :=
  A.true_inputs hn (A.matches_all hn) k i

theorem running_mass {n : ℕ} (hn : n < A.schedule.steps)
    {t : ℝ} (ht : t ∈ Icc (A.edge n) (A.edge (n+1))) (k : Node N) (i : ι) :
    A.ΩP.real {ω | atNode (A.policy.row n ω).1 (ω.2.2 n).1 t = k ∧
      (A.policy.row n ω).2 = i} = (A.block n).n t k i :=
  Branch.transition A.policy hn (A.family n) (A.starting_mass hn.le) ht k i

end Plan
end LSV.BernsteinGrid
