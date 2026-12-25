/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
The auxiliary rigidity argument: pairing a positive kernel with the difference Γ=S−L
through finite cells. S and L are separate finite positive measures;
there is no assumption S−L has a density with respect to κ⊗κ.
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open MeasureTheory Filter Matrix
open scoped Topology

namespace LSV.Rigidity

variable {ι : Type*} [Fintype ι]

/-- Schur positivity on the all-ones vector equals the trace pairing
used in the paper. -/
theorem psd_pairing {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ ∑ i, ∑ j, A i j * B i j := by
  simpa [dotProduct, Matrix.mulVec, Matrix.hadamard_apply] using
    (hA.hadamard hB).dotProduct_mulVec_nonneg (fun _ => (1 : ℝ))

variable {α : Type*} [MeasurableSpace α]

section Cells
variable [MeasurableSpace ι] [MeasurableSingletonClass ι]
  (S L : Measure (α × α)) [IsFiniteMeasure S] [IsFiniteMeasure L]

def pairLabel (c : α → ι) (p : α × α) := (c p.1, c p.2)

/-- Γ(Cᵢ × Cⱼ) as a difference of real masses. -/
def cellDefect (c : α → ι) : Matrix ι ι ℝ := Matrix.of fun i j =>
  (S.map (pairLabel c)).real {(i,j)} - (L.map (pairLabel c)).real {(i,j)}

/-- Exact evaluation of each simple kernel. -/
theorem integrate_cell {c : α → ι} (hc : Measurable c) (A : Matrix ι ι ℝ) :
    (∫ p, A (c p.1) (c p.2) ∂S) =
       ∑ i, ∑ j, A i j * (S.map (pairLabel c)).real {(i,j)} := by
  let f := fun p : ι × ι => A p.1 p.2
  have hp : Measurable (pairLabel c) :=
    (hc.comp measurable_fst).prodMk (hc.comp measurable_snd)
  have hi : Integrable f (S.map (pairLabel c)) := Integrable.of_finite
  change (∫ p, f (pairLabel c p) ∂S) = _
  rw [← integral_map hp.aemeasurable hi.aestronglyMeasurable, integral_fintype hi,
    Fintype.sum_prod_type]
  simp [f, smul_eq_mul, mul_comm]

theorem cell_formula {c : α → ι} (hc : Measurable c) (A : Matrix ι ι ℝ) :
    (∫ p, A (c p.1) (c p.2) ∂S) - (∫ p, A (c p.1) (c p.2) ∂L) =
       ∑ i, ∑ j, A i j * cellDefect S L c i j := by
  rw [integrate_cell S hc, integrate_cell L hc]
  simp only [cellDefect, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]

/-- The quadratic test condition with unrestricted cell constants gives
matrix positivity. Symmetry is only required on these finitely many cells. -/
theorem psd_cellDefect {c : α → ι} (hc : Measurable c)
    (hs : (cellDefect S L c).IsHermitian)
    (hq : ∀ z : ι → ℝ, (∫ p, z (c p.1) * z (c p.2) ∂L)
                        ≤ (∫ p, z (c p.1) * z (c p.2) ∂S)) :
    (cellDefect S L c).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hs
  intro z
  have he := cell_formula S L hc (Matrix.of (fun i j => z i * z j))
  simp only [Matrix.of_apply] at he
  have hn := sub_nonneg.mpr (hq z)
  rw [he] at hn
  simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using hn

theorem cell_pairing {c : α → ι} (hc : Measurable c) {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : (cellDefect S L c).PosSemidef) :
    (∫ p, A (c p.1) (c p.2) ∂L) ≤ (∫ p, A (c p.1) (c p.2) ∂S) := by
  rw [← sub_nonneg, cell_formula S L hc]
  exact psd_pairing hA hB
end Cells

/-- Dominated convergence for a sequence of partitions with possibly
different finite index sets. Each convergence condition is against one of
the two finite measures rather than the product of the dominating marginals. -/
theorem partition_limit (S L : Measure (α × α)) [IsFiniteMeasure S] [IsFiniteMeasure L]
    {n : ℕ → ℕ} (c : ∀ j, α → Fin (n j)) (hc : ∀ j, Measurable (c j))
    (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (hA : ∀ j, (A j).PosSemidef) (hB : ∀ j, (cellDefect S L (c j)).PosSemidef)
    (hb : ∀ j i k, ‖A j i k‖ ≤ 1) (K : α × α → ℝ)
    (hS : ∀ᵐ p ∂S, Tendsto (fun j => A j (c j p.1) (c j p.2)) atTop (𝓝 (K p)))
    (hL : ∀ᵐ p ∂L, Tendsto (fun j => A j (c j p.1) (c j p.2)) atTop (𝓝 (K p))) :
    (∫ p, K p ∂L) ≤ (∫ p, K p ∂S) := by
  let F := fun j (p : α × α) => A j (c j p.1) (c j p.2)
  have hm (j : ℕ) : Measurable (F j) := by
    have hg : Measurable (fun p : Fin (n j) × Fin (n j) => A j p.1 p.2) :=
      measurable_of_finite _
    exact hg.comp (((hc j).comp measurable_fst).prodMk ((hc j).comp measurable_snd))
  have aux (μ : Measure (α × α)) [IsFiniteMeasure μ]
      (ha : ∀ᵐ p ∂μ, Tendsto (fun j => F j p) atTop (𝓝 (K p))) :
      Tendsto (fun j => ∫ p, F j p ∂μ) atTop (𝓝 (∫ p, K p ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun j => (hm j).aestronglyMeasurable) (integrable_const _)
      (fun j => Eventually.of_forall fun p => hb j _ _) ha
  exact le_of_tendsto_of_tendsto' (aux L hL) (aux S hS)
    (fun j => cell_pairing S L (hc j) (hA j) (hB j))

end LSV.Rigidity
