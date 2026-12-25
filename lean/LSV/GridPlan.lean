module

public import LSV.GridCrossMoment
public import LSV.SegmentImmersion

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval
namespace LSV.BernsteinGrid
open Glue Block
variable {Z E ι : Type} [MeasurableSpace Z] [MeasurableSpace E]
  [MeasurableSpace ι] [Fintype ι] [MeasurableSingletonClass ι] {N : ℕ}

/-!
# §6. One schedule for the entire process

No law for the chain, auxiliary mark, starting label, or starting node
is part of the input. The driver with independent fresh increments and
the observable, finite-valued factor labels are inputs.
-/

abbrev Book (N : ℕ) := Tape (Node N) (Segment N)
abbrev RunSpace (Z : Type) (N : ℕ) := Space Z (Node N) (Segment N)
abbrev Coupler (Z E ι : Type) [MeasurableSpace Z] [MeasurableSpace E]
    [MeasurableSpace ι] (N : ℕ) := Policy Z E (Node N) (Segment N) (Node N × ι)

structure Plan (Z E ι : Type) [MeasurableSpace Z] [MeasurableSpace E]
    [MeasurableSpace ι] [Fintype ι] (N : ℕ) where
  schedule : Schedule Z E
  q : ℝ → ProbabilityMeasure ℝ
  L : ℝ → Measure ℝ
  T : ℝ
  input : Input q L T N
  edge : ℕ → ℝ
  zero : edge 0 = 0
  mono : Monotone edge
  stop : ∀ n, edge n ≤ T
  v : ι → ℝ
  hv : ∀ i, 0 < v i
  fallback : ι
  read : ℕ → E → ι
  readable : ∀ n, Measurable (read n)
  κ : ℝ
  hκ : 0 < κ

namespace Plan
variable (A : Plan Z E ι N)

omit [MeasurableSingletonClass ι] in
theorem positive (n : ℕ) (k : Node N) : 0 < Q A.q N (A.edge n) k := by
  obtain ⟨c,hc,h⟩ := A.input.Q_lower (show 0 ≤ A.edge n by rw [← A.zero]; exact A.mono (Nat.zero_le n))
    (le_refl _) (A.stop n)
  exact hc.trans_le (h _ (left_mem_Icc.mpr le_rfl) k)

omit [MeasurableSingletonClass ι] in
theorem column_sum (n : ℕ) : ∑ k, Q A.q N (A.edge n) k = 1 :=
  A.input.Q_sum ⟨A.zero ▸ A.mono (Nat.zero_le n), A.stop n⟩

def initialMeasure : Measure (Node N) :=
  Measure.sum fun k ↦ ENNReal.ofReal (Q A.q N (A.edge 0) k) • Measure.dirac k

instance initial_prob : IsProbabilityMeasure A.initialMeasure where
  measure_univ := by
    rw [initialMeasure, Measure.sum_apply_of_countable,tsum_fintype]
    simp only [smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ (A.positive 0 k).le), A.column_sum]
    simp

def initial : ProbabilityMeasure (Node N) := ⟨A.initialMeasure,inferInstance⟩

omit [MeasurableSingletonClass ι] in
theorem initial_mass (k : Node N) : (A.initial : Measure (Node N)).real {k} =
    Q A.q N (A.edge 0) k := by
  change (A.initialMeasure {k}).toReal = _
  rw [initialMeasure, Measure.sum_apply_of_countable,tsum_fintype,Finset.sum_eq_single k]
  · simp [ENNReal.toReal_ofReal (A.positive _ _).le]
  · intro l _ hl
    simp [hl]
  · simp

end Plan
end LSV.BernsteinGrid
