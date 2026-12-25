module

public import Lane_Flux.UnitReference
public import Lane_Identification.PhysicalRow
public import Lane_RateUI.GridPlan
public import LSV.GridAssemble
public import LSV.SegmentDelayed

@[expose] public section

/-!
# §§5–6. The fixed Bernstein plan for the specified market and factor feed
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal Classical unitInterval
namespace LSV.BernsteinGrid

open LSV.Glue LSV.Identification LSV.RateControl LSV.RateControl.Dyadic
open LSV.RateControl.Input
variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
    {C : Encoding N M} {f : Feed C} {hT : D.T = 1} {n : ℕ}

theorem planInput (M : Market D) (hT : D.T = 1) (n : ℕ) :
    Input (unitReference M hT).q (unitReference M hT).L 1 (degree n) :=
  weighted_input (hq:=(unitReference M hT).hq) (unitReference M hT).support
    (unitReference M hT).meas (unitReference M hT).nn (unitReference M hT).int
    (unitReference_fp M hT)
    ((show 2 ≤ 2*(n+1) by omega).trans (Nat.lt_two_pow_self).le)

abbrev planAt (hT : D.T = 1) (f : Feed C) (n : ℕ) :=
  f.plan (R:=unitReference M hT) hT (planInput M hT n) (cutoff_pos n)

abbrev piecesAt (hT : D.T = 1) (f : Feed C) (n : ℕ) :=
  f.pieces (R:=unitReference M hT) hT (planInput M hT n) (cutoff_pos n)

abbrev planGrid (hT : D.T = 1) (f : Feed C) (n : ℕ) := (piecesAt hT f n).grid

abbrev planPolicy (hT : D.T = 1) (f : Feed C) (n : ℕ) := (planAt hT f n).policy

abbrev planLaw (hT : D.T = 1) (f : Feed C) (n : ℕ) := (planPolicy hT f n).full

abbrev planPast (hT : D.T = 1) (f : Feed C) (n : ℕ) :=
  (planPolicy hT f n).delayed (boundary n)

theorem plan_base (hT : D.T = 1) (f : Feed C) (n : ℕ) :
    MeasurePreserving Prod.fst (planLaw hT f n) (C.Q : Measure (Trail d r)) :=
  policy_base (C:=C) (n:=n) (hT:=hT) (planPolicy hT f n) rfl

theorem plan_segment (hT : D.T = 1) (f : Feed C) (n : ℕ) (i : Cell n) :
    (planPolicy hT f n).family i = ((piecesAt hT f n).segment i).rows (cutoff_pos n) :=
  (planAt hT f n).family i

theorem plan_at_edge (hT : D.T = 1) (f : Feed C) {n k : ℕ} (hk : k ≤ 2^(n+1)) :
    planPast hT f n (boundary n k) = (planPolicy hT f n).past k := by
  refine (planPolicy hT f n).exact_grid (d:=boundary n) ?_ hk
  intro i j hij hj
  have hj' : j ≤ 2^(n+1) := hj
  exact (boundary_step_lt (n:=n) ⟨i,hij.trans_le hj'⟩).trans_le (boundary_mono n hij)

end LSV.BernsteinGrid
