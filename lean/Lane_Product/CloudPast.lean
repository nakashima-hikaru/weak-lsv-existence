module

public import Lane_Product.PlanPast
public import Lane_Rigidity.CloudRealized

@[expose] public section

/-!
# §8. Simultaneous coarse-mark condition, on the original cloud grids.

Every fixed lagged label is admissible on all fine enough dyadic
plans. The plan cutoffs may vary without any extra bound.
-/
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal unitInterval
namespace LSV.ProductMeasure.Spread
open BernsteinGrid BernsteinGrid.Block Glue RateControl
open Statement Identification RateControl.Input RateControl.Dyadic

variable {d r : ℕ} {D : Data d r} {N : Factor D} {M : Market D}
  {C : RateControl.Input.Encoding N M} (V : RateControl.Input.Feed C)
  {R : RateControl.Reference} {κ : ℕ → ℝ}
  (hT : D.T = 1) (hQ : ∀ n, BernsteinGrid.Input R.q R.L 1 (degree n)) (hκ : ∀ n, 0 < κ n)
  {ℱ : ∀ n, Filtration I (inferInstance : MeasurableSpace (RunSpace (Trail d r) (degree n)))}

theorem cloud_past
    (A : ∀ n, Chain (V.pieces hT (hQ n) (hκ n)).grid (V.plan hT (hQ n) (hκ n)).ΩP
      (ℱ n) (CloudPath.X (V.plan hT (hQ n) (hκ n)) n) V.v Prod.fst) :
    ∀ m (i : Fin (2^m)), ∀ᶠ n in atTop,
      TransitionPieces ((A n).observed V.known V.pos V.finite) (openCell 1 m i)
        (lagValue V.v m i ∘ Prod.fst) := by
  intro m i
  filter_upwards [eventually_ge_atTop m] with n hn
  refine plan_past V hT (hQ n) (hκ n) (A n) ?_ (hn.trans (Nat.le_succ n)) i
  intro l t ht
  exact (CloudPath.X_closed (V.plan hT (hQ n) (hκ n)) (n:=n) rfl (fun _ => rfl) l.isLt).mono
    (fun _ hw => hw t ht)

end LSV.ProductMeasure.Spread
