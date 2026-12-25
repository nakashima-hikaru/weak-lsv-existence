module

public import Lane_RateUI.AtomJoint

@[expose] public section

/-! On each segment, identify the two exact predictable rates with
the cloud's speed and variance off a pathwise Lebesgue-null set.
This is the replacement needed under time integrals, not at jump times. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.Glue LSV.BernsteinGrid LSV.BernsteinGrid.Block LSV.RateControl.Dyadic

namespace Input
open LSV.Statement
variable {d r : ℕ} {D : Data d r} {N : Factor D} {M : Market D} {C : Encoding N M}
  {R : Reference} {n : ℕ} {L : Pieces R n} {H : Type*} [MeasurableSpace H]
  {p : Pieces.Controls (Trail d r) (Trail d r) H n}
  {X : Pieces.TapeSpace (Trail d r) H n → SkorokhodD01}
  {hT : D.T = 1}


theorem Feed.policy_rates (V : Feed C) (he : p.schedule = C.schedule hT n)
    (j : Cell n)
    (hl : ∀ ω, (p.row j ω).2 = V.label n j (p.schedule.history j ω.1))
    (hx : ∀ᵐ ω ∂p.full, ∀ t ∈ Icc (boundary n j) (boundary n (j.val+1)),
      X ω t = site (degree n) (Pieces.motion p j t ω)) :
    ∀ᵐ ω ∂p.full, ∀ᵐ t ∂volume.restrict (Ioc (L.segment j).s (L.segment j).b),
      L.grid.d X (feed (V.v ∘ Prod.fst) n) ω t =
        (L.segment j).speed (preNode (p.row j ω).1 (ω.2.2 j).1 t) (p.row j ω).2 t ∧
      L.grid.a X (feed (V.v ∘ Prod.fst) n) ω t =
        (L.segment j).variance (p.row j ω).2 (p.row j ω).1 (ω.2.2 j).1 t := by
  filter_upwards [hx] with ω hw
  have hs : Ioc (L.segment j).s (L.segment j).b ⊆ Ioc (0:ℝ) 1 := by
    rw [L.left,L.right]
    exact Ioc_subset_Ioc (boundary n j).property.1 (boundary n (j.val+1)).property.2
  have hlim : ∀ᵐ t ∂volume.restrict (Ioc (L.segment j).s (L.segment j).b),
      Function.leftLim (X ω) (time t) = X ω (time t) :=
    (left_ae (X ω)).filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))
  filter_upwards [hlim,ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae
    (preNode_eq (p.row j ω).1 (ω.2.2 j).1)] with t hleft ht hnode
  have ht' : (time t : ℝ) = t := by
    rw [Dyadic.time,projIcc_of_mem zero_le_one (Ioc_subset_Icc_self (hs ht))]
  have hi : time t ∈ Ioc (boundary n j) (boundary n (j.val+1)) := by
    rw [L.left,L.right] at ht
    change (boundary n j:ℝ) < (time t:ℝ) ∧ (time t:ℝ) ≤ (boundary n (j.val+1):ℝ)
    rw [ht']
    exact ht
  have hpre : prior (degree n) X (time t) ω = preNode (p.row j ω).1 (ω.2.2 j).1 t := by
    rw [prior,hleft,hw _ (Ioc_subset_Icc_self hi),readSite_eq (degree_pos n),Pieces.motion,ht',hnode]
  have hlabel : L.grid.mark (feed (V.v ∘ Prod.fst) n) (time t) ω = (p.row j ω).2 := by
    rw [hl,he]
    exact V.read_mark hT L.labels j.isLt hi Prod.fst ω
  simp only [Blocks.d,Blocks.a,Blocks.read]
  rw [L.grid_on j hi,hpre,hlabel,ht']
  exact ⟨rfl,rfl⟩

variable {ℱ : Filtration I (inferInstance : MeasurableSpace (Pieces.TapeSpace (Trail d r) H n))}

theorem Feed.policy_pred (V : Feed C) (he : p.schedule = C.schedule hT n)
    (hp : ∀ k ≤ 2^(n+1), p.past k ≤ ℱ (boundary n k)) :
    IsStronglyPredictable ℱ (feed (V.v ∘ Prod.fst) n) :=
  approximate_predictable (policy_history p V he hp)

theorem Feed.policy_int (V : Feed C) (L : Pieces R n) (he : p.schedule = C.schedule hT n)
    (hp : ∀ k ≤ 2^(n+1), p.past k ≤ ℱ (boundary n k))
    (ha : ∀ t, Measurable[ℱ t] (fun ω => X ω t)) :
    Integrable (Function.uncurry (L.grid.d X (feed (V.v ∘ Prod.fst) n))) (rateLaw p.full) ∧
    Integrable (Function.uncurry (L.grid.a X (feed (V.v ∘ Prod.fst) n))) (rateLaw p.full) := by
  have hv := V.policy_pred he hp
  exact ⟨L.grid.d_int p.full ha hv,L.grid.a_int p.full ha hv⟩

end Input
end LSV.RateControl
