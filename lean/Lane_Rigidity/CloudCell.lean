/-
Sections 6–7. Deterministic facts about a single finite cloud.
Even clouds with simultaneous arrows have right-constant paths.
On a sample whose fictitious earlier arrows change the starting
state, we hold that state on the open interval instead. The
decision uses only the history at the left endpoint.
-/
module

public import LSV.GridArrows
public import LSV.ArrowPaths
public import LSV.ArrowHistory
public import Lane_RateUI.TimeMesh
public import LSV.GridJumps

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped unitInterval ENNReal

namespace LSV.CloudPath
open BernsteinGrid Arrows GridStop RateControl.Dyadic

variable {N n l : ℕ} {s t : I} {Ω : Type*}

def safe (s : I) (k : Node N) (z : Block.Cloud N) (t : I) : Node N :=
  if Block.atNode k z s = k then Block.atNode k z t else k

theorem safe_start (s : I) (k : Node N) (z : Block.Cloud N) :
    safe s k z s = k := by
  unfold safe
  split <;> first | assumption | rfl

theorem safe_real {k : Node N} {z : Block.Cloud N} (h : Block.atNode k z s = k) (t : I) :
    safe s k z t = Block.atNode k z t := ite_eq_left h

theorem node_right (k : Node N) (z : Block.Cloud N) (t : I) :
    ∀ᶠ u : I in 𝓝[≥] t, Block.atNode k z u = Block.atNode k z t := by
  have h := Arrows.eventually_right Prod.fst z
    (fun e => Arrows.jump Prod.fst Block.update k e z)
    (r := fun t : I => t.val) continuous_subtype_val (fun _ _ h => h) t
  exact h.mono fun _ hu => congrArg (k+·) hu

theorem node_left (k : Node N) (z : Block.Cloud N) (t : I) :
    ∀ᶠ u : I in 𝓝[<] t, Block.atNode k z u = Block.preNode k z t := by
  have h := Arrows.eventually_left Prod.fst z
    (fun e => Arrows.jump Prod.fst Block.update k e z)
    (r := fun t : I => t.val) continuous_subtype_val (fun _ _ h => h) t
  exact h.mono fun _ hu => (congrArg (k+·) hu).trans
    (Arrows.left_eq Prod.fst Block.update k z t).symm

theorem safe_right (s : I) (k : Node N) (z : Block.Cloud N) (t : I) :
    ∀ᶠ u : I in 𝓝[≥] t, safe s k z u = safe s k z t := by
  filter_upwards [node_right k z t] with u hu
  simp only [safe,hu]

theorem safe_left (s : I) (k : Node N) (z : Block.Cloud N) (t : I) :
    ∃ a, ∀ᶠ u : I in 𝓝[<] t, safe s k z u = a := by
  refine ⟨if Block.atNode k z s = k then Block.preNode k z t else k,?_⟩
  filter_upwards [node_left k z t] with u hu
  simp only [safe,hu]

theorem node_jump (k : Node N) {z : Block.Cloud N} (hz : DistinctTimes Prod.fst z)
    {t : I} (ht : 0 < t) (w : ℝ)
    (hl : Tendsto (fun u : I => site N (Block.atNode k z u)) (𝓝[<] t) (𝓝 w)) :
    |site N (Block.atNode k z t) - w| ≤ 1 / (N:ℝ) := by
  let g := fun e => Arrows.reward Prod.fst Block.update k (fun i => site N i) e z
  have eqn (u : I) : site N (Block.atNode k z u) =
      site N k + through Prod.fst z u g :=
    change_of_state Prod.fst Block.update k hz (fun i => site N i) u
  have hm := Arrows.eventually_left Prod.fst z g
    (r := fun u : I => u.val) continuous_subtype_val (fun _ _ h => h) t
  have hi : Tendsto (fun u : I => site N (Block.atNode k z u))
      (𝓝[<] t) (𝓝 (site N k + before Prod.fst z t g)) :=
    tendsto_const_nhds.congr' (hm.mono fun u hu => ((eqn u).trans (congrArg (site N k+·) hu)).symm)
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  rw [eqn,tendsto_nhds_unique hl hi,add_sub_add_left_eq_sub,one_div]
  exact Arrows.jump_bound hz (by positivity) (fun e => Block.abs_delta e _) _

end LSV.CloudPath
