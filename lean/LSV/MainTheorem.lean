module

public import LSV.GridMartingales
public import Lane_Flux.PlanClosure

@[expose] public section

/-!
# Weak existence in local stochastic volatility — Theorem 1.1

The two supplied solutions, Model data and assumptions (A1), (A2) are
universally quantified *inside* the target. There are no proof inputs.
-/

namespace LSV.Statement

theorem theorem1_1 : Theorem1_1 :=
  BernsteinGrid.theorem1_1_of_plan_marts
    (fun hT f n ↦ BernsteinGrid.plan_martingales hT f n)

end LSV.Statement
