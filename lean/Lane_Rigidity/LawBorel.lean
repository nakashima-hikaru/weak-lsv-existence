/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
Measurability facts for the compact law space in the auxiliary rigidity argument. Mathlib
uses the Giry sigma algebra on ProbabilityMeasure. We identify it with
the Borel sigma algebra of weak convergence here, on a compact Polish base.
-/
module

public import Lane_Rigidity.YoungCompactness
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.DenseEmbedding

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology BoundedContinuousFunction

namespace LSV.Young
variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  [CompactSpace A] [PolishSpace A]

theorem law_polish : PolishSpace (ProbabilityMeasure A) := by
  let : MetricSpace (ProbabilityMeasure A) := metrizableSpaceMetric _
  infer_instance

omit [PolishSpace A] in
theorem integral_continuous_test (μ : Measure A) [IsProbabilityMeasure μ] :
    Continuous (fun f : C(A,ℝ) => ∫ x, f x ∂μ) := by
  apply Metric.continuous_iff.mpr
  intro f ε hε
  refine ⟨ε,hε,?_⟩
  intro g hg
  have hi (u : C(A,ℝ)) : Integrable u μ :=
    Integrable.of_bound u.continuous.measurable.aestronglyMeasurable ‖u‖
      (Eventually.of_forall u.norm_coe_le_norm)
  rw [dist_eq_norm,← integral_sub (hi g) (hi f)]
  have he : ‖∫ x, g x-f x ∂μ‖ ≤ ‖g-f‖ * μ.real univ :=
    norm_integral_le_of_norm_le_const (Eventually.of_forall (g-f).norm_coe_le_norm)
  rw [probReal_univ,mul_one] at he
  exact he.trans_lt (by rwa [dist_eq_norm] at hg)

/-- One fixed sequence of continuous tests separates all compact laws. -/
theorem law_coordinates_injective {d : ℕ → C(A,ℝ)} (hd : DenseRange d) :
    Function.Injective (fun p : ProbabilityMeasure A => fun n : ℕ =>
      ∫ x, d n x ∂(p : Measure A)) := by
  intro p q h
  have h' := hd.equalizer (integral_continuous_test (p : Measure A))
    (integral_continuous_test (q : Measure A)) h
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact congrFun h' f.toContinuousMap

omit [CompactSpace A] in
theorem giry_le_borel :
    (inferInstance : MeasurableSpace (ProbabilityMeasure A)) ≤ borel (ProbabilityMeasure A) := by
  change MeasurableSpace.comap (fun p : ProbabilityMeasure A => p.toMeasure)
    (inferInstance : MeasurableSpace (Measure A)) ≤ _
  let : MeasurableSpace (ProbabilityMeasure A) := borel _
  let : BorelSpace (ProbabilityMeasure A) := ⟨rfl⟩
  rw [← measurable_iff_comap_le]
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure _ isPiSystem_isClosed
  · intro s hs
    change IsClosed s at hs
    apply ENNReal.measurable_of_tendsto
      (fun n => (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction
        (hs.apprSeq n)).measurable)
    exact tendsto_pi_nhds.mpr (fun p => HasOuterApproxClosed.tendsto_lintegral_apprSeq hs _)
  · rw [BorelSpace.measurable_eq (α := A),borel_eq_generateFrom_isClosed]

theorem borel_le_giry :
    borel (ProbabilityMeasure A) ≤ (inferInstance : MeasurableSpace (ProbabilityMeasure A)) := by
  let d := denseSeq C(A,ℝ)
  let F := fun p : ProbabilityMeasure A => fun n : ℕ => ∫ x, d n x ∂(p : Measure A)
  have hc : Continuous F := continuous_pi (fun n =>
    ProbabilityMeasure.continuous_integral_continuousMap (d n))
  have hi : Function.Injective F := law_coordinates_injective (denseRange_denseSeq _)
  let K : Kernel (ProbabilityMeasure A) A := ⟨fun p => p.toMeasure,measurable_subtype_coe⟩
  have hm : Measurable F := measurable_pi_iff.mpr fun n =>
    ((d n).continuous.measurable.stronglyMeasurable.integral_kernel (κ := K)).measurable
  let σ := (inferInstance : MeasurableSpace (ProbabilityMeasure A))
  suffices @Measurable _ _ σ (borel (ProbabilityMeasure A)) id from fun _ hs => this hs
  let : MeasurableSpace (ProbabilityMeasure A) := borel _
  let : BorelSpace (ProbabilityMeasure A) := ⟨rfl⟩
  have : PolishSpace (ProbabilityMeasure A) := law_polish
  exact (hc.measurableEmbedding hi).measurable_comp_iff.mp hm

/-- Local name rather than a global instance, to avoid imposing a
topology where a kernel is used only as a measurable map. -/
theorem law_borel : BorelSpace (ProbabilityMeasure A) :=
  ⟨le_antisymm giry_le_borel borel_le_giry⟩

end LSV.Young
