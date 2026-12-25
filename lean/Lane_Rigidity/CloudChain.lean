/-
Sections 6–7. The actual right-constant path through successive dyadic
blocks. At every boundary use the incoming state; at the final time
use the last successor. This prescription is càdlàg on *every* sample,
even outside the full-measure set on which the Poisson construction
gives the correct states.
-/
module

public import Lane_Rigidity.CloudCell

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped unitInterval ENNReal

namespace LSV.CloudPath
open BernsteinGrid Arrows GridStop RateControl.Dyadic

variable {N n l : ℕ} {s t : I} {Ω : Type*}

theorem index_boundary (hl : l ≤ 2^(n+1)) :
    index n (boundary n l) = l := by
  have hp : 0 < mesh₁ n := Lag.mesh_pos zero_lt_one _
  rw [index,boundary_val hl,mul_div_cancel_right₀ _ hp.ne',Nat.floor_natCast]

theorem zero_boundary (n : ℕ) : boundary n 0 = 0 := by
  apply Subtype.ext
  rw [boundary_val (Nat.zero_le _),Nat.cast_zero,zero_mul]
  rfl

theorem terminal_boundary (n : ℕ) : boundary n (2^(n+1)) = 1 := by
  apply Subtype.ext
  rw [boundary_val le_rfl,mesh₁,Lag.mesh]
  change ((2^(n+1):ℕ):ℝ)*(1/(2:ℝ)^(n+1)) = 1
  push_cast
  field_simp

theorem index_before (n : ℕ) (ht : t < 1) :
    index n t < 2^(n+1) := by
  rcases (index_le n t).eq_or_lt with h|h
  · have h' := delayed_le n t
    rw [delayed,h,terminal_boundary] at h'
    exact (ht.not_ge h').elim
  · exact h

theorem upper_active (n : ℕ) (ht : t < 1) : t < boundary n (index n t+1) := by
  have hp : 0 < mesh₁ n := Lag.mesh_pos zero_lt_one _
  change (t:ℝ) < (boundary n (index n t+1):ℝ)
  rw [boundary_val (index_before n ht),Nat.cast_succ,← div_lt_iff₀ hp]
  exact Nat.lt_floor_add_one _

theorem index_of_window (hl : l < 2^(n+1))
    (ht : t ∈ Ico (boundary n l) (boundary n (l+1))) : index n t = l := by
  have hp : 0 < mesh₁ n := Lag.mesh_pos zero_lt_one _
  apply Nat.floor_eq_iff (div_nonneg t.property.1 hp.le) |>.mpr
  rw [le_div_iff₀ hp,div_lt_iff₀ hp,← boundary_val hl.le,← Nat.cast_succ,← boundary_val hl]
  exact ht

variable (U : ℕ → Ω → Node N) (Z : ℕ → Ω → Block.Cloud N)

/-- The finite-state trajectory prior to converting nodes to prices. -/
def state (n : ℕ) (U : ℕ → Ω → Node N) (Z : ℕ → Ω → Block.Cloud N) (ω : Ω) (t : I) :=
  safe (boundary n (index n t)) (U (index n t) ω) (Z (index n t) ω) t

theorem state_start (ω : Ω) (hl : l ≤ 2^(n+1)) :
    state n U Z ω (boundary n l) = U l ω := by
  rw [state,index_boundary hl,safe_start]

theorem state_inside (ω : Ω) (hl : l < 2^(n+1))
    (ht : t ∈ Ico (boundary n l) (boundary n (l+1))) :
    state n U Z ω t = safe (boundary n l) (U l ω) (Z l ω) t := by
  rw [state,index_of_window hl ht]

theorem state_right (ω : Ω) (ht : t < 1) :
    ∀ᶠ u in 𝓝[>] t, state n U Z ω u = state n U Z ω t := by
  have hu := (safe_right (boundary n (index n t)) (U (index n t) ω)
    (Z (index n t) ω) t).filter_mono (nhdsWithin_mono t Ioi_subset_Ici_self)
  filter_upwards [hu,self_mem_nhdsWithin, (show ∀ᶠ u in 𝓝[>] t, u < boundary n
    (index n t+1) from (gt_mem_nhds (upper_active n ht)).filter_mono nhdsWithin_le_nhds)]
    with u he ht' hb
  have htu : t < u := ht'
  rw [state_inside U Z ω (index_before n ht) ⟨(delayed_le n t).trans htu.le,hb⟩,he]
  rfl

theorem state_left (ω : Ω) (ht : 0 < t) :
    ∃ k, ∀ᶠ u in 𝓝[<] t, state n U Z ω u = k := by
  obtain ⟨l,hl,h⟩ := existing n ht
  obtain ⟨hs,hb⟩ := (cell_iff hl t).mpr h
  obtain ⟨a,ha⟩ := safe_left (boundary n l) (U l ω) (Z l ω) t
  refine ⟨a,?_⟩
  filter_upwards [ha,self_mem_nhdsWithin,(show ∀ᶠ u in 𝓝[<] t, boundary n l < u
    from (lt_mem_nhds hs).filter_mono nhdsWithin_le_nhds)] with u hu hu' hlt
  exact (state_inside U Z ω hl ⟨hlt.le,lt_of_lt_of_le hu' hb⟩).trans hu

theorem state_cadlag (n : ℕ) (ω : Ω) :
    IsCadlagOnIcc (fun t => site N (state n U Z ω t)) := by
  constructor
  · intro t ht
    apply tendsto_const_nhds.congr'
    exact (state_right (n:=n) U Z ω ht).mono fun u hu =>
      congrArg (fun k : Node N => site N k) hu.symm
  · intro t ht
    obtain ⟨k,h⟩ := state_left (n:=n) U Z ω ht
    exact ⟨site N k,tendsto_const_nhds.congr' (h.mono fun u hu =>
      congrArg (fun k : Node N => site N k) hu.symm)⟩

def chain (n : ℕ) (U : ℕ → Ω → Node N) (Z : ℕ → Ω → Block.Cloud N)
    (ω : Ω) : SkorokhodD01 := ⟨fun t => site N (state n U Z ω t),state_cadlag U Z n ω⟩

end LSV.CloudPath
