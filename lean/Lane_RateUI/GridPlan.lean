module

public import LSV.GridInduction
public import Lane_RateUI.PolicyChain
public import Lane_RateUI.BranchTransfer

@[expose] public section

/-! The actual dyadic plan. Rates are supplied by the Bernstein construction;
a block has random input masses determined from the law already run up to
the previous edge. The sole coupling parameter here is the positive κ. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.Glue LSV.BernsteinGrid LSV.BernsteinGrid.Block LSV.RateControl.Dyadic

namespace Dyadic

theorem boundary_mono (n : ℕ) : Monotone (boundary n) := by
  intro i j hij
  apply monotone_projIcc zero_le_one
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (LSV.Lag.mesh_pos zero_lt_one _).le

theorem boundary_mesh {n : ℕ} (j : Cell n) :
    (boundary n (j.val+1):ℝ) - boundary n j = mesh₁ n := by
  rw [boundary_val j.isLt,boundary_val j.isLt.le,Nat.cast_succ]
  ring

theorem boundary_step_lt {n : ℕ} (j : Cell n) :
    boundary n j < boundary n (j.val+1) := by
  change (boundary n j:ℝ) < (boundary n (j.val+1):ℝ)
  rw [← sub_pos, boundary_mesh]
  exact LSV.Lag.mesh_pos zero_lt_one _

end Dyadic

namespace Input
open LSV.Statement

namespace Feed

variable {d r : ℕ} {D : Data d r} {N : Factor D} {M : Market D} {C : Encoding N M}
  {R : Reference} {n : ℕ} {κ : ℝ} (V : Feed C)
  (hT : D.T = 1) (hQ : BernsteinGrid.Input R.q R.L 1 (degree n)) (hκ : 0 < κ)

def plan : Plan (Trail d r) (Trail d r) (Fin ((n+1)^2)) (degree n) where
  schedule := C.schedule hT n
  q := R.q
  L := R.L
  T := 1
  input := hQ
  edge j := boundary n j
  zero := congrArg Subtype.val (boundary_zero n)
  mono := fun _ _ h => boundary_mono n h
  stop := fun j => (boundary n j).property.2
  v := labels n
  hv := labels_pos
  fallback := ⟨0,by positivity⟩
  read := V.label n
  readable := V.label_meas n
  κ := κ
  hκ := hκ

def pieces : Pieces R n where
  segment j := (V.plan hT hQ hκ).block j
  price _ := rfl
  flux _ := rfl
  left _ := rfl
  right _ := rfl
  labels _ := rfl

theorem plan_label (j : Cell n) (ω : RunSpace (Trail d r) (degree n)) :
    ((V.plan hT hQ hκ).policy.row j ω).2 =
      V.label n j ((C.schedule hT n).history j ω.1) :=
  (V.plan hT hQ hκ).label_row j ω

theorem plan_initial (j : Cell n) (k : Node (degree n)) (i : Fin ((n+1)^2)) :
    (V.plan hT hQ hκ).ΩP.real {ω | (V.plan hT hQ hκ).policy.row j ω = (k,i)} =
      ((V.pieces hT hQ hκ).segment j).m k i :=
  (V.plan hT hQ hκ).starting_mass j.isLt.le k i

theorem plan_rows (j : Cell n) :
    ∃ (b : ℝ) (hb : 0 < b), (V.plan hT hQ hκ).policy.family j =
      ((V.pieces hT hQ hκ).segment j).rows hb :=
  ⟨κ,hκ,(V.plan hT hQ hκ).family j⟩

end Feed
end Input
end LSV.RateControl
