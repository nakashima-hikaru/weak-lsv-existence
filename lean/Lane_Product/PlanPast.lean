module

public import Lane_Product.PolicyPieces
public import Lane_RateUI.GridPlan

@[expose] public section

/-!
# §8. The coarse-mark condition for the actual dyadic plan.

No extra mass or transition assumption remains. The path to which
the chain is attached must be the segment price on closed cells,
including each non-origin left endpoint.
-/
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal unitInterval
namespace LSV.ProductMeasure.Spread
open BernsteinGrid BernsteinGrid.Block Glue RateControl
open Statement Identification RateControl.Input RateControl.Dyadic

variable {d r : ℕ} {D : Data d r} {N : Factor D} {M : Market D}
  {C : RateControl.Input.Encoding N M} (V : RateControl.Input.Feed C)
  {n : ℕ} {R : RateControl.Reference} {κ : ℝ}
  (hT : D.T = 1) (hQ : BernsteinGrid.Input R.q R.L 1 (degree n)) (hκ : 0 < κ)
  {ℱ : Filtration I (inferInstance : MeasurableSpace (RunSpace (Trail d r) (degree n)))}
  {X : RunSpace (Trail d r) (degree n) → SkorokhodD01}
  (A : Chain (V.pieces hT hQ hκ).grid (V.plan hT hQ hκ).ΩP ℱ X V.v Prod.fst)

theorem plan_past
    (hx : ∀ l : Cell n, ∀ t ∈ Icc (boundary n l) (boundary n (l.val+1)),
      ∀ᵐ w ∂(V.plan hT hQ hκ).ΩP,
        X w t = site (degree n) (atNode ((V.plan hT hQ hκ).policy.row l w).1 (w.2.2 l).1 t))
    {m : ℕ} (hmn : m ≤ n+1) (i : Fin (2^m)) :
    TransitionPieces (A.observed V.known V.pos V.finite) (openCell 1 m i)
      (lagValue V.v m i ∘ Prod.fst) := by
  let p := V.plan hT hQ hκ
  let G := (V.pieces hT hQ hκ).grid
  refine policy_pieces V (V.pieces hT hQ hκ) p.policy (A.observed V.known V.pos V.finite)
    (hT:=hT) (hκ:=hκ) rfl (fun l => p.family l) (V.plan_initial hT hQ hκ) ?_ ?_ hmn i
  · intro l t ht
    filter_upwards [hx l t ht] with w hw
    change readSite (degree n) (X w (Dyadic.time t)) = _
    rw [time_coe,hw,readSite_eq (degree_pos n)]
  · intro l t ht
    apply Eventually.of_forall
    intro w
    change G.mark (feed (V.v ∘ Prod.fst) n) (Dyadic.time t) w = _
    rw [time_coe]
    exact (V.read_mark (G:=G) hT A.labels l.isLt ht Prod.fst w).trans
      (V.plan_label hT hQ hκ l w).symm

end LSV.ProductMeasure.Spread
