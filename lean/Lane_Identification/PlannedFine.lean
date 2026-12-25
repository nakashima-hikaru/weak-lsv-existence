module

public import Lane_Identification.ChainReadout
public import Lane_Flux.ChainFine
public import Lane_Flux.PlanPrices

@[expose] public section

/-!
# Mixed moments on the fine time grid with delayed observations

The canonical plan specifies the coupling, the filtration at grid times,
the path and the coefficients.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open scoped ENNReal BoundedContinuousFunction unitInterval

namespace LSV.Identification

open Glue BernsteinGrid RateControl RateControl.Dyadic RateControl.Input

variable {d r : ℕ} {D : Data d r} {N : Factor D} {M : Market D}
    {C : Encoding N M} {hT : D.T = 1} {f : Feed C}

theorem planned_fine (A : ∀ n, PlanChain hT f n) :
    ChainFine (f:=f) (hT:=hT) (G:=planGrid hT f) A := by
  intro δ hδ
  filter_upwards [grid_precision hδ] with n hn
  exact fine_on_chain (L:=piecesAt hT f n) (V:=f) (p:=planPolicy hT f n)
    (hT:=hT) (A n) rfl (plan_segment hT f n)
    (fun _ hk => plan_at_edge hT f hk) (plan_labelled hT f n) (plan_closed hT f n) hn

end LSV.Identification
