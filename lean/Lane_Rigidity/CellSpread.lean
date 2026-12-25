/-
§8. Full endpoint cells, with δ₁ outside. The parameter t is
untouched. The selector proof does not require an explicit rounding
rule at a half-integer; it uses the half-open sets of §5.
-/
module

public import Lane_Rigidity.FiniteRows
public import Lane_Rigidity.BernsteinNodes

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.GridKernel
open Young BernsteinGrid RigidityGrid

variable {N : ℕ}

def unitRow : Measure V := Measure.dirac ⟨1,show (0:ℝ) < 1 from zero_lt_one⟩

def gridSet (k : Node N) : Set ST := Icc (0:ℝ) 1 ×ˢ cell N k

theorem grid_meas (k : Node N) : MeasurableSet (gridSet k) :=
  measurableSet_Icc.prod (cell_meas _ _)

theorem unique_cell {k i : Node N} {x : ST} (hk : x ∈ gridSet k) (hi : x ∈ gridSet i) : k = i := by
  apply Fin.ext
  rcases lt_trichotomy k.val i.val with h|h|h
  · exact False.elim (disjoint_left.mp (cell_disjoint h) hk.2 hi.2)
  · exact h
  · exact False.elim (disjoint_left.mp (cell_disjoint h) hi.2 hk.2)

open Classical in
def spreadLaw (μ : ℝ → Node N → Measure V) (x : ST) : Measure V :=
  if h : ∃ k : Node N, x ∈ gridSet k then μ x.1 h.choose else unitRow

theorem spread_on (μ : ℝ → Node N → Measure V) {x : ST} {k : Node N} (hk : x ∈ gridSet k) :
    spreadLaw μ x = μ x.1 k := by
  have h : ∃ k : Node N, x ∈ gridSet k := ⟨k,hk⟩
  rw [spreadLaw,dite_eq_left h]
  exact congrArg _ (unique_cell h.choose_spec hk)

theorem spread_off (μ : ℝ → Node N → Measure V) {x : ST} (h : ¬∃ k : Node N, x ∈ gridSet k) :
    spreadLaw μ x = unitRow := by
  rw [spreadLaw,dite_eq_right h]

theorem spread_meas (μ : ℝ → Node N → Measure V) (hm : ∀ k, Measurable (fun t => μ t k)) :
    Measurable (spreadLaw μ) := by
  intro A hA
  have he : spreadLaw μ ⁻¹' A =
      (⋃ k, gridSet k ∩ (fun x : ST => μ x.1 k) ⁻¹' A) ∪
        ((⋃ k : Node N, gridSet k)ᶜ ∩ (fun _ : ST => unitRow) ⁻¹' A) := by
    ext x
    constructor
    · intro hx
      by_cases h : ∃ k : Node N, x ∈ gridSet k
      · obtain ⟨k,hk⟩ := h
        refine Or.inl (mem_iUnion.mpr ⟨k,hk,?_⟩)
        change μ x.1 k ∈ A
        rw [← spread_on μ hk]
        exact hx
      · exact Or.inr ⟨fun hc => h (mem_iUnion.mp hc),
          (spread_off μ h) ▸ (show spreadLaw μ x ∈ A from hx)⟩
    · rintro (hx|hx)
      · obtain ⟨k,hk,hx⟩ := mem_iUnion.mp hx
        rw [mem_preimage,spread_on μ hk]
        exact hx
      · rw [mem_preimage,spread_off μ (fun h => hx.1 (mem_iUnion.mpr h))]
        exact hx.2
  rw [he]
  exact (MeasurableSet.iUnion fun k =>
    (grid_meas k).inter ((hm k).comp measurable_fst hA)).union
      ((MeasurableSet.iUnion grid_meas).compl.inter (measurable_const hA))

theorem spread_site {t : ℝ} (hN : 0 < N) (ht : t ∈ Icc (0:ℝ) 1) (k : Node N) :
    (t,site N k) ∈ gridSet k := by
  have hp : (0:ℝ) < (N:ℝ)⁻¹/2 := by positivity
  exact ⟨ht,sub_le_self _ hp.le,lt_add_of_pos_right _ hp⟩

theorem spread_cells (hN : 0 < N) (μ : ℝ → Node N → Measure V) (f : Measure V → ℝ) :
    Cellwise N (fun x => f (spreadLaw μ x)) := by
  intro t k hk y hy
  let j : Node N := ⟨k,Nat.lt_succ_of_le hk⟩
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · have hx : (t,y) ∈ gridSet j := ⟨ht,hy⟩
    exact congrArg f ((spread_on μ hx).trans (spread_on μ (spread_site hN ht j)).symm)
  · have ho (x : ℝ) : spreadLaw μ (t,x) = unitRow :=
      spread_off μ (by rintro ⟨_,h⟩; exact ht h.1)
    simp only [ho]

end LSV.GridKernel
