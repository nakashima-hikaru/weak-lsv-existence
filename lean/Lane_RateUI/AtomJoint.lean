module

public import Lane_RateUI.BranchMass
public import Lane_RateUI.Segments

@[expose] public section

/-! §6–7. From exact rows on each segment of the final policy to the
joint atom identity used by UI. Neither a weak convergence assumption
nor independence of a node and its label is used. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.Glue LSV.BernsteinGrid LSV.BernsteinGrid.Block LSV.RateControl.Dyadic

namespace Pieces

variable {R : Reference} {n : ℕ}
  {Z E H : Type*} [MeasurableSpace Z] [MeasurableSpace E] [MeasurableSpace H]

abbrev Controls (Z E H : Type*) [MeasurableSpace Z] [MeasurableSpace E] [MeasurableSpace H]
    (n : ℕ) := Policy Z E H (Segment (degree n)) (Node (degree n) × Fin ((n+1)^2))

abbrev TapeSpace (Z H : Type*) (n : ℕ) := Space Z H (Segment (degree n))

def motion (p : Controls Z E H n) (j : ℕ) (t : ℝ) (ω : TapeSpace Z H n) :=
  atNode (p.row j ω).1 (ω.2.2 j).1 t

/-- The three interfaces to the explicit chain: conditional law, initial
masses, and the observation of the segment's cloud from the price tape. -/
structure Matches (L : Pieces R n) (p : Controls Z E H n)
    (X : TapeSpace Z H n → SkorokhodD01) : Prop where
  rows : ∀ j : Cell n, ∃ (κ : ℝ) (hκ : 0 < κ), p.family j = (L.segment j).rows hκ
  init : ∀ (j : Cell n) k i,
    p.full.real {ω | p.row j ω = (k,i)} = (L.segment j).m k i
  node : ∀ (j : Cell n) (t : I),
    t ∈ Icc (boundary n j) (boundary n (j.val+1)) →
    current (degree n) X t =ᵐ[p.full] motion p j t

variable {L : Pieces R n} {p : Controls Z E H n} {X : TapeSpace Z H n → SkorokhodD01}

theorem matches_of_site
    (hr : ∀ j : Cell n, ∃ (κ : ℝ) (hκ : 0 < κ), p.family j = (L.segment j).rows hκ)
    (hm : ∀ (j : Cell n) k i, p.full.real {ω | p.row j ω = (k,i)} = (L.segment j).m k i)
    (hx : ∀ (j : Cell n) (t : I), t ∈ Icc (boundary n j) (boundary n (j.val+1)) →
      ∀ᵐ ω ∂p.full, X ω t = site (degree n) (motion p j t ω)) : Matches L p X := by
  refine ⟨hr,hm,fun j t ht => ?_⟩
  filter_upwards [hx j t ht] with ω h
  rw [current,h,readSite_eq (degree_pos n)]

theorem Matches.row_mass (h : Matches L p X)
    (hs : p.schedule.steps = 2^(n+1)) (j : Cell n) (t : I)
    (ht : t ∈ Icc (boundary n j) (boundary n (j.val+1))) (k : Node (degree n))
    (i : Fin ((n+1)^2)) :
    p.full.real {ω | current (degree n) X t ω = k ∧ (p.row j ω).2 = i}
      = (L.segment j).n t k i := by
  obtain ⟨κ,hκ,hr⟩ := h.rows j
  have hj : j.val < p.schedule.steps := hs.symm ▸ j.isLt
  have ht' : (t:ℝ) ∈ Icc (L.segment j).s (L.segment j).b := by
    rw [L.left,L.right]
    exact ht
  rw [← Branch.transition p hj hr (h.init j) ht' k i]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [h.node j t ht] with ω he
  change (_ = k ∧ _ = i) ↔ (motion p j t ω = k ∧ _ = i)
  rw [he]

theorem Matches.atom_of_marks (h : Matches L p X)
    (hs : p.schedule.steps = 2^(n+1)) {U : I → TapeSpace Z H n → ℝ}
    (hl : ∀ t : I, L.grid.mark U t =ᵐ[p.full] fun ω => (p.row (which n t) ω).2) :
    L.grid.AtomLaw p.full X U := by
  intro t k i
  rw [L.grid_at,← h.row_mass hs (which n t) t (which_closed n t) k i]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hl t] with ω he
  rw [he]

end Pieces

namespace Input
open LSV.Statement
variable {d r : ℕ} {D : Data d r} {N : Factor D} {M : Market D} {C : Encoding N M}
  {R : Reference} {n : ℕ} {L : Pieces R n} {H : Type*} [MeasurableSpace H]
  {p : Pieces.Controls (Trail d r) (Trail d r) H n}
  {X : Pieces.TapeSpace (Trail d r) H n → SkorokhodD01}
  {hT : D.T = 1}

theorem Feed.policy_atom (V : Feed C) (he : p.schedule = C.schedule hT n)
    (hl : ∀ (j : Cell n) ω, (p.row j ω).2 = V.label n j (p.schedule.history j ω.1))
    (h : Pieces.Matches L p X) :
    L.grid.AtomLaw p.full X (feed (V.v ∘ Prod.fst) n) := by
  refine h.atom_of_marks (by rw [he];rfl) (fun t => Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [hl,he]
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with h₀|h₀
  · rw [←h₀,which_zero]
    exact V.read_initial hT L.labels Prod.fst ω
  · exact V.read_mark hT L.labels (which n t).isLt (which_in n h₀) Prod.fst ω

end Input
end LSV.RateControl
