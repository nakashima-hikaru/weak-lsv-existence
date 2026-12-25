/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
The auxiliary rigidity argument on the compactification. The result is phrased using the
subsequence criterion for convergence in measure; no metric choice on the
law space affects the statement.
-/
module

public import Lane_Rigidity.DiracRow
public import Lane_Rigidity.StableMetric

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Young
open Rigidity
variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  [CompactSpace A] [PolishSpace A]
  {X : Type*} [MeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]
  {Z : ℕ → X → Triple A} {r q : X → ProbabilityMeasure A} {a : C(A,ℝ)}

local instance : BorelSpace (ProbabilityMeasure A) := law_borel
local instance : PolishSpace (ProbabilityMeasure A) := law_polish

omit [CompactSpace A] [PolishSpace A] in
theorem moment_measurable (a : C(A,ℝ)) : Measurable (moment a) :=
  (Measure.measurable_lintegral
    (undoLevel_measurable.comp a.continuous.measurable).ennreal_ofReal).comp
      measurable_subtype_coe

omit [CompactSpace A] [PolishSpace A] in
theorem centre_measurable (a : C(A,ℝ)) (hr : Measurable r) (hq : Measurable q) :
    Measurable (fun x => centre a (r x) (q x)) :=
  hr.prodMk (hq.prodMk (clipLevel_measurable.comp ((moment_measurable a).comp hr).ennreal_toReal))


end LSV.Young
