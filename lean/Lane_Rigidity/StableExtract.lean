/-
Standard Borel corollary of the paper's conditioning argument. This is useful
to extract a Young law from a sequence on a space-time grid in §8.
It is not a restriction on the base of Theorem 4.1.
-/
module

public import Lane_Rigidity.PairExtraction

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Young

theorem extract {X T : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [TopologicalSpace T] [MeasurableSpace T] [PolishSpace T] [BorelSpace T]
    [CompactSpace T] [Nonempty T] (μ : Measure X) [IsFiniteMeasure μ] (Z : ℕ → X → T)
    (hZ : ∀ n, Measurable (Z n)) :
    ∃ (s : ℕ → ℕ) (K : Kernel X T), StrictMono s ∧ IsMarkovKernel K ∧ Stable μ (Z ∘ s) K := by
  let := upgradeStandardBorel X
  obtain ⟨s,K,hs,hK,h⟩ := extract_pair μ measurable_id Z hZ
  refine ⟨s,K,hs,hK,?_⟩
  simpa only [Across, Stable, Measure.map_id, id_eq] using h

end LSV.Young
