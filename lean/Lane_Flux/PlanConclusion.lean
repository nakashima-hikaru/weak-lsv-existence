module

public import Lane_Flux.ChainConclusion
public import Lane_Flux.PlanPrices
public import Lane_Flux.ScaleConclusion

@[expose] public section

/-!
# End-to-end reduction for Theorem 1.1

Create the canonical market plan using the original inputs. The separate
deterministic time change then transports the fully specified conclusion
back to the original horizon.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal Classical unitInterval
namespace LSV.BernsteinGrid

open LSV.Glue LSV.Identification LSV.RateControl LSV.RateControl.Dyadic
open LSV.RateControl.Input
variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
    {C : Encoding N M} {f : Feed C} {hT : D.T = 1} {n : ℕ}

theorem plan_history_all (hT : D.T = 1) (f : Feed C) :
    ChainHistory C (planLaw hT f) (planPrice hT f) (fun _ ↦ Prod.fst) :=
  plan_history hT f

theorem plan_cuts (hT : D.T = 1) (f : Feed C) :
    ChainCuts (planPast hT f) (fun j ↦ (Prod.fst : RunSpace (Trail d r) (degree j) → _)) :=
  plan_known hT f

theorem nonempty_of_plan (h : A1 M N) (A : ∀ n, PlanChain hT f n)
    (hpast : ChainPast (f:=f) (G:=planGrid hT f) A)
    (he : ChainFine (f:=f) (G:=planGrid hT f) A) :
    Nonempty (Coupling M N) :=
  nonempty_of_chains (f:=f) (G:=planGrid hT f) (p:=planLaw hT f)
    (ℱ:=planPast hT f) (X:=planPrice hT f) (b:=fun _ ↦ Prod.fst)
    h A (plan_base hT f) (plan_history_all hT f) hpast (plan_cuts hT f) he

theorem theorem1_1_of_plans
    (H : ∀ {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
      {C : Encoding N M} (hT : D.T = 1) (f : Feed C),
        ∃ A : ∀ n, PlanChain hT f n,
          ChainPast (f:=f) (G:=planGrid hT f) A ∧ ChainFine (f:=f) (G:=planGrid hT f) A) :
    Theorem1_1 := by
  apply theorem1_1_of_unit
  intro d r D hT M N h1 h2
  let C := LSV.RateControl.Input.source N M hT
  obtain ⟨f⟩ := feed_exists C hT h2
  obtain ⟨A,hp,hf⟩ := H hT f
  exact nonempty_of_plan (hT:=hT) (f:=f) h1 A hp hf

end LSV.BernsteinGrid
