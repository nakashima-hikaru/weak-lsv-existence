module

public import Lane_Flux.CanonicalPlan
public import Lane_Rigidity.CloudRealized

@[expose] public section

/-!
# §6. Read the actual cloud path on its delayed tape

The only remaining inputs to obtaining a Chain on each finite grid are
the martingale and square martingale of its compensated price.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal Classical unitInterval
namespace LSV.BernsteinGrid

open LSV.Glue LSV.Identification LSV.RateControl LSV.RateControl.Dyadic
open LSV.RateControl.Input
variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
    {C : Encoding N M} {f : Feed C} {hT : D.T = 1} {n : ℕ}
open LSV.CloudPath LSV.GridStop

abbrev planPrice (hT : D.T = 1) (f : Feed C) (n : ℕ) := X (planAt hT f n) n

theorem plan_closed (hT : D.T = 1) (f : Feed C) (n : ℕ) :
    ∀ i : Cell n, ∀ᵐ ω ∂planLaw hT f n,
      ∀ t ∈ Icc (boundary n i) (boundary n (i.val+1)),
        planPrice hT f n ω t = site (degree n) (Pieces.motion (planPolicy hT f n) i t ω) :=
  fun i ↦ X_closed (planAt hT f n) (n:=n) rfl (fun _ ↦ rfl) i.isLt

theorem plan_adapted (hT : D.T = 1) (f : Feed C) (n : ℕ) (t : I) :
    Measurable[planPast hT f n t] (fun ω ↦ planPrice hT f n ω t) :=
  X_adapted (planAt hT f n) (n:=n) rfl (fun _ ↦ rfl) t

theorem plan_labelled (hT : D.T = 1) (f : Feed C) (n : ℕ) :
    ∀ (j : Cell n) ω, ((planPolicy hT f n).row j ω).2 =
      f.label n j ((planPolicy hT f n).schedule.history j ω.1) :=
  f.plan_label (R:=unitReference M hT) hT (planInput M hT n) (cutoff_pos n)

theorem plan_known (hT : D.T = 1) (f : Feed C) (n : ℕ) :
    ∀ k ≤ 2^(n+1), Measurable[planPast hT f n (boundary n k)]
      ((hist d r).cut (boundary n k) ∘ (Prod.fst : RunSpace (Trail d r) (degree n) → _)) := by
  intro k hk
  rw [plan_at_edge hT f hk]
  have h : Measurable[(planPolicy hT f n).past k]
      ((planPolicy hT f n).schedule.history k ∘ (Prod.fst : RunSpace (Trail d r) (degree n) → _)) :=
    measurable_fst.comp (comap_measurable ((planPolicy hT f n).observed k))
  exact h

theorem plan_history (hT : D.T = 1) (f : Feed C) (n : ℕ) :
    (hist d r).atGrid C.Q (jointLaw (planLaw hT f n) (planPrice hT f n) Prod.fst) n := by
  refine policy_at_grid (n:=n) (C:=C) (hT:=hT) (planPolicy hT f n) rfl
    (X_meas (planAt hT f n) n) ?_
  intro k hk t ht
  rw [← plan_at_edge hT f hk]
  exact (plan_adapted hT f n t).mono ((planPast hT f n).mono ht) le_rfl

abbrev planFeed (f : Feed C) (n : ℕ) :=
  feed (f.v ∘ (Prod.fst : RunSpace (Trail d r) (degree n) → _)) n

abbrev planM (hT : D.T = 1) (f : Feed C) (n : ℕ) :=
  (planGrid hT f n).compensated (planPrice hT f n) (planFeed f n)

abbrev planA (hT : D.T = 1) (f : Feed C) (n : ℕ) :=
  (planGrid hT f n).a (planPrice hT f n) (planFeed f n)

def PlanMarts (hT : D.T = 1) (f : Feed C) (n : ℕ) : Prop :=
  Martingale (planM hT f n) (planPast hT f n) (planLaw hT f n) ∧
  Martingale (fun t ω ↦ (planM hT f n t ω)^2 - LSV.GridStop.clock (planA hT f n ω) t)
    (planPast hT f n) (planLaw hT f n)

abbrev PlanChain (hT : D.T = 1) (f : Feed C) (n : ℕ) :=
  Chain (planGrid hT f n) (planLaw hT f n) (planPast hT f n) (planPrice hT f n) f.v Prod.fst

theorem plan_chain (h : PlanMarts hT f n) : PlanChain hT f n :=
  f.policy_chain (p:=planPolicy hT f n) (L:=piecesAt hT f n) (X:=planPrice hT f n)
    (ℱ:=planPast hT f n) (hT:=hT) rfl (plan_labelled hT f n)
    (fun j ↦ ⟨_,cutoff_pos n,plan_segment hT f n j⟩)
    (f.plan_initial (R:=unitReference M hT) hT (planInput M hT n) (cutoff_pos n))
    (plan_closed hT f n) (fun _ hk ↦ (plan_at_edge hT f hk).ge)
    (X_meas (planAt hT f n) n) (plan_adapted hT f n)
    (X_jumps (planAt hT f n) (n:=n) rfl (fun _ ↦ rfl)) h.1 h.2

end LSV.BernsteinGrid
