module

public import Lane_Identification.BlockPacket
public import Lane_RateUI.PolicyRates
public import Lane_RateUI.BranchTransfer

@[expose] public section

/-!
# The row cash and variance of the actual Bernstein chain

The mixed moment is recovered from the segment laws, while the price
increments and variance fields are read on the final (uncompleted) tape.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open scoped ENNReal BoundedContinuousFunction unitInterval

namespace LSV.Identification

open Glue BernsteinGrid RateControl RateControl.Dyadic RateControl.Input

variable {d r n : ℕ} {D : Data d r} {N : Factor D} {M : Market D}
    {C : Encoding N M} {hT : D.T = 1} {H : Type*} [MeasurableSpace H]
    {R : Reference} {L : Pieces R n} {V : Feed C}
    {p : Pieces.Controls (Trail d r) (Trail d r) H n}
    {X : Pieces.TapeSpace (Trail d r) H n → SkorokhodD01}
    {ℱ : Filtration I (inferInstance : MeasurableSpace (Pieces.TapeSpace (Trail d r) H n))}
    {δ : ℝ}

lemma chain_readout (A : Chain L.grid p.full ℱ X V.v Prod.fst)
    (he : p.schedule = C.schedule hT n) (j : Cell n)
    (hp : p.family j = (L.segment j).rows (cutoff_pos n))
    (hl : ∀ ω, (p.row j ω).2 = V.label n j (p.schedule.history j ω.1))
    (hx : ∀ᵐ ω ∂p.full, ∀ t ∈ Icc (boundary n j) (boundary n (j.val+1)),
      X ω t = site (degree n) (Pieces.motion p j t ω)) :
    (∀ᵐ ω ∂p.full, A.dyn.M (boundary n (j.val+1)) ω - A.dyn.M (boundary n j) ω =
       (L.segment j).Mrow (p.row j ω).2 (p.row j ω).1 (L.segment j).b (ω.2.2 j).1) ∧
    (∀ᵐ ω ∂p.full, ∀ᵐ s ∂volume.restrict (Ioc (L.segment j).s (L.segment j).b),
       A.dyn.a ω s = (L.segment j).variance (p.row j ω).2 (p.row j ω).1 (ω.2.2 j).1 s) := by
  have hj : j.val < p.schedule.steps := by rw [he]; exact j.isLt
  have ht : boundary n j ≤ boundary n (j.val+1) := Input.time_order n (Nat.le_succ j.val)
  have hb := V.policy_rates (L := L) he j hl hx
  let B := L.segment j
  have hrow := Branch.cloud_ae p hj hp
    (P := fun k i z => B.Mrow i k B.b z = site (degree n) (Block.atNode k z B.b) -
      site (degree n) (Block.atNode k z B.s) +
      ∫ s in Ioc B.s B.b, B.speed (Block.preNode k z s) i s) (by
        intro i k
        filter_upwards [B.no_ties i,B.begin_node i k] with z hz hk
        rw [B.Mrow_eq i k hz le_rfl,hk])
  refine ⟨?_,hb.mono fun _ h => h.mono fun _ he' => he'.2⟩
  filter_upwards [A.dyn.increment,A.dyn.integrable_d.prod_right_ae,hb,hrow,hx] with
    ω hw hi hu hz hm
  have h1 : X ω (boundary n j) =
      site (degree n) (Block.atNode (p.row j ω).1 (ω.2.2 j).1 B.s) := by
    rw [show B.s = _ from L.left j]
    exact hm _ ⟨le_rfl,ht⟩
  have h2 : X ω (boundary n (j.val+1)) =
      site (degree n) (Block.atNode (p.row j ω).1 (ω.2.2 j).1 B.b) := by
    rw [show B.b = _ from L.right j]
    exact hm _ ⟨ht,le_rfl⟩
  have hi' : GridStop.clock (A.dyn.d ω) (boundary n (j.val+1)) -
      GridStop.clock (A.dyn.d ω) (boundary n j) =
      ∫ s in Ioc B.s B.b, B.speed (Block.preNode (p.row j ω).1 (ω.2.2 j).1 s)
        (p.row j ω).2 s := by
    rw [GridStop.clock_sub (d := A.dyn.d ω) ht hi,← L.left j,← L.right j]
    exact integral_congr_ae (hu.mono fun _ h' => h'.1)
  rw [hw,hw,h1,h2,hz,← hi']
  ring

/-- This is the exact existential conclusion needed by ChainFine for one
sufficiently deep chain. -/
theorem fine_on_chain (A : Chain L.grid p.full ℱ X V.v Prod.fst)
    (he : p.schedule = C.schedule hT n)
    (hp : ∀ j : Cell n, p.family j = (L.segment j).rows (cutoff_pos n))
    (hpast : ∀ k ≤ 2^(n+1), ℱ (boundary n k) = p.past k)
    (hl : ∀ j : Cell n, ∀ ω, (p.row j ω).2 = V.label n j (p.schedule.history j ω.1))
    (hx : ∀ j : Cell n, ∀ᵐ ω ∂p.full, ∀ t ∈ Icc (boundary n j) (boundary n (j.val+1)),
      X ω t = site (degree n) (Pieces.motion p j t ω))
    (hc : RowTolerance n δ ∧ (degree n:ℝ)⁻¹ ≤ δ^2) :
    ∃ (Z ξ : ℕ → Pieces.TapeSpace (Trail d r) H n → ℝ) (cutoff : ℝ),
      cutoff ≤ δ^2 ∧
      (∀ᵐ ω ∂p.full, ∀ i < 2^(n+1),
        Z i ω = dep D.ρ (boundary n (i+1)) ω.1 - dep D.ρ (boundary n i) ω.1) ∧
      FineMoments p.full (gridPast ℱ (LSV.Lag.mesh_pos zero_lt_one (n+1)).le)
        (blockInc A.dyn.M (mesh₁ n)) Z ξ (Function.uncurry A.dyn.a)
        (mesh₁ n) (2^(n+1)) δ cutoff := by
  have hlen : 2^(n+1) ≤ p.schedule.steps := by rw [he]; exact le_rfl
  have hr (j : Cell n) := chain_readout A he j (hp j) (hl j) (hx j)
  exact ⟨segmentShock p (mesh₁ n),p.increment,_,hc.2,
    Eventually.of_forall (fun ω i _ => shock_eq_dep p he i ω),
    fine_of_pieces p L A.dyn hc.1 hlen hp hpast (fun j => (hr j).1) (fun j => (hr j).2)⟩

end LSV.Identification
