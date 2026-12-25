/-
Sections 6–7. The Skorokhod path of the actual feedback run.
The history at a left endpoint sees the incoming state, never a
future cloud. All almost-sure statements are under the final law.
-/
module

public import Lane_Rigidity.CloudBorel
public import LSV.SegmentDelayed
public import Lane_RateUI.BranchTransfer

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped unitInterval ENNReal

namespace LSV.CloudPath
open BernsteinGrid Arrows GridStop RateControl.Dyadic

variable {N n l : ℕ} {s t : I} {Ω : Type*}

open Glue RateControl

variable {Z E ι : Type} [MeasurableSpace Z] [MeasurableSpace E]
  [MeasurableSpace ι] [Fintype ι] [MeasurableSingletonClass ι]
  (A : Plan Z E ι N)

def incomingNode (l : ℕ) (ω : RunSpace Z N) := (A.policy.row l ω).1

def X (n : ℕ) : RunSpace Z N → SkorokhodD01 :=
  chain n (incomingNode A) Policy.cloud

omit [MeasurableSingletonClass ι] in
theorem X_meas (n : ℕ) : Measurable (X A n) :=
  measurable_chain _ _ _ (fun l => (Branch.row_meas A.policy l).fst) Policy.cloud_meas

omit [MeasurableSingletonClass ι] in
theorem X_boundary (hl : l ≤ 2^(n+1)) (ω : RunSpace Z N) :
    X A n ω (boundary n l) = site N (A.policy.row l ω).1 :=
  at_boundary _ _ ω hl

omit [MeasurableSingletonClass ι] in
theorem X_zero (n : ℕ) (ω : RunSpace Z N) :
    X A n ω 0 = site N ω.2.1 := by
  have h : X A n ω 0 = site N (A.policy.row 0 ω).1 := at_zero _ _ _ _
  rw [h,A.node_row]
  rfl

omit [MeasurableSingletonClass ι] in
theorem X_sites (n : ℕ) (ω : RunSpace Z N) (t : I) :
    X A n ω t ∈ range (fun k : Node N => site N k) :=
  sites _ _ _ _ _

omit [MeasurableSingletonClass ι] in
theorem X_bounds (n : ℕ) (ω : RunSpace Z N) (t : I) :
    X A n ω t ∈ Icc (0 : ℝ) 1 :=
  site_bounds _ _ _ _ _

variable (hstep : A.schedule.steps = 2^(n+1))
    (hedge : ∀ i, A.edge i = (boundary n i : ℝ))

include hedge in
omit [MeasurableSingletonClass ι] in
theorem X_next (i : ℕ) (ω : RunSpace Z N) :
    incomingNode A (i+1) ω =
      Block.atNode (incomingNode A i ω) (Policy.cloud i ω) (boundary n (i+1)) := by
  rw [← hedge]
  exact A.row_next i ω

include hstep in
theorem X_distinct (hl : l < 2^(n+1)) :
    ∀ᵐ ω ∂A.ΩP, DistinctTimes Prod.fst (Policy.cloud l ω) :=
  Branch.cloud_ae A.policy (j:=l) (show l < A.schedule.steps from hstep ▸ hl)
    (A.family l) (P:=fun _ _ z => DistinctTimes Prod.fst z)
    (fun i _ => (A.block l).no_ties i)

include hstep hedge

theorem X_initial (hl : l < 2^(n+1)) :
    ∀ᵐ ω ∂A.ΩP, Block.atNode (incomingNode A l ω) (Policy.cloud l ω) (boundary n l) =
      incomingNode A l ω := by
  rw [← hedge]
  exact Branch.cloud_ae A.policy (j:=l) (show l < A.schedule.steps from hstep ▸ hl)
    (A.family l) (P:=fun k _ z => Block.atNode k z (A.edge l) = k)
    (fun i k => (A.block l).begin_node i k)

omit [MeasurableSingletonClass ι] in
theorem X_adapted (t : I) :
    Measurable[A.policy.delayed (boundary n) t] (fun ω => X A n ω t) := by
  apply adapted (incomingNode A) Policy.cloud (A.policy.delayed (boundary n))
    (n:=n) (fun i _ => X_next A hedge i)
  · intro i hi
    have hi' : i < A.policy.schedule.steps := show i < A.schedule.steps from hstep ▸ hi
    exact (Branch.row_past A.policy i).fst.mono
      (A.policy.past_in (boundary n) hi'.le le_rfl) le_rfl
  · intro i hi u hu
    have hi' : i < A.policy.schedule.steps := show i < A.schedule.steps from hstep ▸ hi
    exact measurable_iff_comap_le.mpr (A.policy.current_in (boundary n) hi' hu.1)

theorem X_closed (hl : l < 2^(n+1)) :
    ∀ᵐ ω ∂A.ΩP, ∀ t ∈ Icc (boundary n l) (boundary n (l+1)),
      X A n ω t = site N (Block.atNode (A.policy.row l ω).1 (ω.2.2 l).1 t) :=
  closed_ae _ _ hl (X_next A hedge l) (X_initial A hstep hedge hl)

theorem X_jumps :
    ∀ᵐ ω ∂A.ΩP, JumpsLE (1/(N:ℝ)) (X A n ω) :=
  jumps_ae _ _ (fun i _ => X_next A hedge i) (fun _ => X_initial A hstep hedge)
    (fun _ => X_distinct A hstep)

end LSV.CloudPath
