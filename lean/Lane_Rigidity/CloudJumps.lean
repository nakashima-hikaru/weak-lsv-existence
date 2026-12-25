/-
Sections 6–7. Endpoint agreement and comparison of path jumps.
Null sets are independent of the time argument, including the dyadic
boundaries, and the range bound holds on every sample.
-/
module

public import Lane_Rigidity.CloudChain

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped unitInterval ENNReal

namespace LSV.CloudPath
open BernsteinGrid Arrows GridStop RateControl.Dyadic

variable {N n l : ℕ} {s t : I} {Ω : Type*}

variable (U : ℕ → Ω → Node N) (Z : ℕ → Ω → Block.Cloud N)

theorem at_boundary (ω : Ω) (hl : l ≤ 2^(n+1)) :
    chain n U Z ω (boundary n l) = site N (U l ω) :=
  congrArg (fun i : Node N => site N i) (state_start U Z ω hl)

theorem at_zero (n : ℕ) (ω : Ω) :
    chain n U Z ω 0 = site N (U 0 ω) := by
  simpa only [zero_boundary] using at_boundary (n:=n) U Z ω (Nat.zero_le _)

theorem sites (n : ℕ) (ω : Ω) (t : I) :
    chain n U Z ω t ∈ range (fun i : Node N => site N i) :=
  ⟨state n U Z ω t,rfl⟩

theorem site_bounds (n : ℕ) (ω : Ω) (t : I) :
    chain n U Z ω t ∈ Icc (0:ℝ) 1 := by
  obtain ⟨i,hi⟩ := sites U Z n ω t
  rw [← hi]
  change (i.val:ℝ) / (N:ℝ) ∈ Icc (0:ℝ) 1
  by_cases hn : N = 0
  · simp [hn]
  refine ⟨by positivity,(div_le_one (by positivity : 0 < (N:ℝ))).mpr ?_⟩
  exact_mod_cast Nat.le_of_lt_succ i.isLt

theorem closed_cell (ω : Ω) (hl : l < 2^(n+1))
    (hU : U (l+1) ω = Block.atNode (U l ω) (Z l ω) (boundary n (l+1)))
    (h0 : Block.atNode (U l ω) (Z l ω) (boundary n l) = U l ω)
    (ht : t ∈ Icc (boundary n l) (boundary n (l+1))) :
    chain n U Z ω t = site N (Block.atNode (U l ω) (Z l ω) t) := by
  rcases ht.2.eq_or_lt with rfl|hb
  · rw [at_boundary U Z ω hl,hU]
  · change site N (state n U Z ω t) = _
    rw [state_inside U Z ω hl ⟨ht.1,hb⟩,safe_real h0]

theorem jumps (ω : Ω)
    (hU : ∀ l < 2^(n+1), U (l+1) ω = Block.atNode (U l ω) (Z l ω) (boundary n (l+1)))
    (h0 : ∀ l < 2^(n+1), Block.atNode (U l ω) (Z l ω) (boundary n l) = U l ω)
    (hz : ∀ l < 2^(n+1), DistinctTimes Prod.fst (Z l ω)) :
    JumpsLE (1/(N:ℝ)) (chain n U Z ω) := by
  intro t ht w hw
  obtain ⟨i,hi,h⟩ := existing n ht
  have hm := (cell_iff hi t).mpr h
  have hc := fun {s} (hs : s ∈ Icc (boundary n i) (boundary n (i+1))) =>
    closed_cell U Z ω hi (hU i hi) (h0 i hi) hs
  rw [hc (Ioc_subset_Icc_self hm)]
  apply node_jump _ (hz i hi) ht w
  apply hw.congr'
  filter_upwards [self_mem_nhdsWithin,(show ∀ᶠ u in 𝓝[<] t, boundary n i < u
    from (lt_mem_nhds hm.1).filter_mono nhdsWithin_le_nhds)] with u hu hlt
  exact hc ⟨hlt.le,(show u < t from hu).le.trans hm.2⟩

variable [MeasurableSpace Ω] {P : Measure Ω}

theorem closed_ae (hl : l < 2^(n+1))
    (hU : ∀ ω, U (l+1) ω = Block.atNode (U l ω) (Z l ω) (boundary n (l+1)))
    (h0 : ∀ᵐ ω ∂P, Block.atNode (U l ω) (Z l ω) (boundary n l) = U l ω) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc (boundary n l) (boundary n (l+1)),
      chain n U Z ω t = site N (Block.atNode (U l ω) (Z l ω) t) :=
  h0.mono fun ω hw _ ht => closed_cell U Z ω hl (hU ω) hw ht

theorem jumps_ae
    (hU : ∀ l < 2^(n+1), ∀ ω, U (l+1) ω =
      Block.atNode (U l ω) (Z l ω) (boundary n (l+1)))
    (h0 : ∀ l < 2^(n+1), ∀ᵐ ω ∂P, Block.atNode (U l ω) (Z l ω) (boundary n l) = U l ω)
    (hz : ∀ l < 2^(n+1), ∀ᵐ ω ∂P, DistinctTimes Prod.fst (Z l ω)) :
    ∀ᵐ ω ∂P, JumpsLE (1/(N:ℝ)) (chain n U Z ω) := by
  have ha : ∀ᵐ ω ∂P, ∀ l < 2^(n+1), Block.atNode (U l ω) (Z l ω) (boundary n l) = U l ω := by
    simp only [ae_all_iff]; exact h0
  have hb : ∀ᵐ ω ∂P, ∀ l < 2^(n+1), DistinctTimes Prod.fst (Z l ω) := by
    simp only [ae_all_iff]; exact hz
  filter_upwards [ha,hb] with ω hw hv
  exact jumps U Z ω (fun i hi => hU i hi ω) hw hv

end LSV.CloudPath
