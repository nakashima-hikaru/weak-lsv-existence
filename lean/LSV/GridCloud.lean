module

public import LSV.GridArrowPush

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
namespace LSV.BernsteinGrid.Block
open Arrows
variable {ι : Type*} [Fintype ι] {N : ℕ} (B : Block ι N)

/-! # Exact clock projections evaluated at the left node.
The state may subsequently be replaced by the right-continuous one in
Lebesgue-time integrals, but not in the arrow reward. -/

def atom (k l : Node N) := single k l

theorem atom_eq (k l : Node N) : atom k l = if l = k then 1 else 0 := by
  simp [atom,single,Fin.val_inj]

theorem atom_bound (k a b : Node N) : |atom k a - atom k b| ≤ 1 := by
  rw [atom_eq,atom_eq]
  split_ifs <;> norm_num

def obs (k₀ : Node N) (f : Node N → ℝ) : Arrow N → Cloud N → ℝ :=
  reward Prod.fst update k₀ f

theorem obs_meas (k₀ : Node N) (f : Node N → ℝ) :
    Measurable (Function.uncurry (obs k₀ f)) := by
  have h : Measurable (fun z : Arrow N × Cloud N ↦ preNode k₀ z.2 z.1.1) :=
    (preNode_meas k₀).comp (measurable_snd.prodMk measurable_fst.fst)
  have hf : Measurable f := Measurable.of_discrete
  exact (hf.comp ((update_meas N).comp (measurable_fst.prodMk h))).sub (hf.comp h)

theorem obs_causal (k₀ : Node N) (f : Node N → ℝ) : Causal Prod.fst (obs k₀ f) :=
  reward_causal Prod.fst update k₀ f

theorem obs_jump (k₀ : Node N) (f : Node N → ℝ) (ω : Cloud N)
    (h : DistinctTimes Prod.fst ω) (t : ℝ) :
    f (atNode k₀ ω t) = f k₀ + through Prod.fst ω t (fun e ↦ obs k₀ f e ω) :=
  change_of_state Prod.fst update k₀ h f t

def spot (k₀ : Node N) := obs k₀ (fun k ↦ site N k)

theorem spot_bound (k₀ : Node N) (e : Arrow N) (ω : Cloud N) :
    |spot k₀ e ω| ≤ (N:ℝ)⁻¹ := abs_delta e (preNode k₀ ω e.1)

theorem good_spot (i : ι) (k₀ : Node N) :
    Good Prod.fst (B.marks i).clock (spot k₀) :=
  of_bounded _ (obs_meas _ _) (obs_causal _ _) (spot_bound k₀)

theorem good_atom (i : ι) (k₀ k : Node N) :
    Good Prod.fst (B.marks i).clock (obs k₀ (atom k)) :=
  of_bounded _ (obs_meas _ _) (obs_causal _ _) (fun _ _ ↦ atom_bound _ _ _)

theorem atom_projection (i : ι) (k₀ k : Node N) (ω : Cloud N) {t : ℝ} (ht : t ≤ B.b) :
    compensator Prod.fst (B.marks i).clock (obs k₀ (atom k)) t ω =
      ∫ u in Ioc B.s t, B.generator i u k (atNode k₀ ω u) := by
  have hm : Measurable (fun e ↦ obs k₀ (atom k) e ω) :=
    (obs_meas k₀ (atom k)).comp (measurable_id.prodMk measurable_const)
  refine ((B.marks i).integral_until hm (c:=1) (fun _ ↦ atom_bound _ _ _) ht).trans ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (preNode_eq k₀ ω)] with u hu
  rw [← hu]
  exact (B.push_eq i u (F:=fun e ↦ obs k₀ (atom k) e ω) (H:=fun e ↦
    single k (update e (preNode k₀ ω u)) - single k (preNode k₀ ω u))
    (fun _ ↦ rfl)).trans (B.push_generator i u k _)

end LSV.BernsteinGrid.Block
