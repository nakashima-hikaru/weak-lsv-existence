module

public import Lane_Flux.PlanConclusion
public import Lane_Identification.PlannedFine
public import Lane_Product.CloudPast

@[expose] public section

/-!
# all the way from the two martingales of each specified tape to Theorem 1.1

The assumptions are exclusively about the actual finite grids. Even their
spatial marginal laws are not inputs. The market and factor are arbitrary
specified weak inputs, and no parameter floors are introduced.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal Classical unitInterval
namespace LSV.BernsteinGrid

open LSV.Glue LSV.Identification LSV.RateControl LSV.RateControl.Dyadic
open LSV.RateControl.Input
variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
    {C : Encoding N M} {f : Feed C} {hT : D.T = 1} {n : ℕ}
open LSV.ProductMeasure.Spread

theorem coupling_of_plan_marts (h : A1 M N)
    (hm : ∀ n, PlanMarts hT f n) : Nonempty (Coupling M N) := by
  let A : ∀ n, PlanChain hT f n := fun n ↦ plan_chain (hm n)
  exact nonempty_of_plan (hT:=hT) (f:=f) h A
    (cloud_past (R:=unitReference M hT) (ℱ:=planPast hT f)
      f hT (planInput M hT) cutoff_pos A)
    (planned_fine A)

def TapeMarts : Prop :=
  ∀ {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
      {C : Encoding N M} (hT : D.T = 1) (f : Feed C) (n : ℕ), PlanMarts hT f n

theorem unit_of_plan_marts (H : TapeMarts) : UnitTheorem := by
  intro d r D hT M N h1 h2
  obtain ⟨f⟩ := feed_exists (LSV.RateControl.Input.source N M hT) hT h2
  exact coupling_of_plan_marts (hT:=hT) (f:=f) h1 (H hT f)

theorem theorem1_1_of_plan_marts (H : TapeMarts) : Theorem1_1 :=
  theorem1_1_of_unit (unit_of_plan_marts H)

end LSV.BernsteinGrid
