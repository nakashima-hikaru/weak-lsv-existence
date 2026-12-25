module

public import Lane_Product.CloudPast
public import Lane_Flux.PlanPrices
public import Lane_Flux.PastFields

@[expose] public section

/-! # §8. Piecewise testing for every genuine Bernstein plan. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal Classical unitInterval
namespace LSV.BernsteinGrid
open LSV.Glue LSV.Identification LSV.RateControl LSV.RateControl.Dyadic
open LSV.RateControl.Input
variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
    {C : Encoding N M} {f : Feed C} {hT : D.T = 1}

theorem cloud_chain_past (A : ∀ n, PlanChain hT f n) :
    ChainPast (f:=f) (G:=planGrid hT f) (p:=planLaw hT f) (ℱ:=planPast hT f)
      (X:=planPrice hT f) (b:=fun _ => Prod.fst) A :=
  LSV.ProductMeasure.Spread.cloud_past (R:=unitReference M hT) (ℱ:=planPast hT f)
    f hT (planInput M hT) cutoff_pos A

end LSV.BernsteinGrid
