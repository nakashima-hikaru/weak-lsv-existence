module

public import LSV.SegmentAppend
public import LSV.SegmentFuture

@[expose] public section

/-!
# §6. Conditional transfer on past events

Z is a standard Gaussian increment independent of the joint past X.
Indicators of events in the joint history may be varied arbitrarily
inside a row, not just over the initial row itself.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace LSV.Glue
open TerminalLaw
variable {ι Ω S E : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace E]
  {Q : Measure Ω} [IsProbabilityMeasure Q]
  [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
  {R : ι → ProbabilityMeasure (ℝ × S)} {L : Ω → ι} {Z : Ω → ℝ} {X : Ω → E}
  {A : Set E} {i : ι} {Δ : ℝ}

omit [IsProbabilityMeasure Q] in
lemma restricted_normal (hz : MeasurePreserving Z Q (normal : Measure ℝ))
    (h : IndepFun X Z Q) (hA : MeasurableSet A) :
    (Q.restrict (X ⁻¹' A)).map Z = Q (X ⁻¹' A) • (normal : Measure ℝ) := by
  rw [restricted_law hz.measurable h.symm hA, hz.map_eq]

lemma normal_standardized (hΔ : 0 < Δ) :
    MeasurePreserving (fun z : ℝ ↦ √Δ * z / √Δ)
      (normal : Measure ℝ) (normal : Measure ℝ) := by
  have he : (fun z : ℝ ↦ √Δ * z / √Δ) = id := by
    funext z
    exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hΔ).ne'
  rw [he]
  exact ⟨measurable_id, Measure.map_id⟩

def rowError (R : ι → ProbabilityMeasure (ℝ × S)) (i : ι) (Δ z : ℝ) :=
  (√Δ * z - draw R i z)^2

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
lemma rowError_meas (R : ι → ProbabilityMeasure (ℝ × S)) (i : ι) (Δ : ℝ) :
    Measurable (rowError R i Δ) :=
  ((measurable_id'.const_mul _).sub (draw_law R i).measurable).pow_const _

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
lemma normal_rowError (hΔ : 0 < Δ) {μ : ProbabilityMeasure ℝ}
    (hm : MeasurePreserving (fun z ↦ z / √Δ) (terminal R i : Measure ℝ) (μ : Measure ℝ))
    (h2 : unitSecond μ) :
    Integrable (rowError R i Δ) (normal : Measure ℝ) ∧
    (∫ z, rowError R i Δ z ∂(normal : Measure ℝ)) = Δ * cost μ := by
  have h := coupling_integrable (D := fun z : ℝ ↦ √Δ * z) (Real.sqrt_pos.mpr hΔ)
    (normal_standardized hΔ) hm h2
  have h' := coupling_cost (D := fun z : ℝ ↦ √Δ * z) (Real.sqrt_pos.mpr hΔ)
    (normal_standardized hΔ) hm
  rw [Real.sq_sqrt hΔ.le] at h'
  unfold rowError draw
  simpa only [xi, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hΔ).ne'] using And.intro h h'

def deviation (R : ι → ProbabilityMeasure (ℝ × S)) (L : Ω → ι) (Z : Ω → ℝ)
    (Δ : ℝ) (ω : Ω) := (√Δ * Z ω - mark R L Z ω)^2

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
theorem past_rowError (hΔ : 0 < Δ) {μ : ProbabilityMeasure ℝ}
    (hm : MeasurePreserving (fun z ↦ z / √Δ) (terminal R i : Measure ℝ) (μ : Measure ℝ))
    (h2 : unitSecond μ) (hX : Measurable X) (hz : MeasurePreserving Z Q (normal : Measure ℝ))
    (h : IndepFun X Z Q) (hA : MeasurableSet A) (hi : ∀ ω ∈ X ⁻¹' A, L ω = i) :
    IntegrableOn (deviation R L Z Δ) (X ⁻¹' A) Q ∧
    (∫ ω in X ⁻¹' A, deviation R L Z Δ ω ∂Q) =
      (Q (X ⁻¹' A)).toReal * (Δ * cost μ) := by
  have hξ := restricted_normal hz h hA
  have he : deviation R L Z Δ =ᵐ[Q.restrict (X ⁻¹' A)] (rowError R i Δ ∘ Z) := by
    filter_upwards [ae_restrict_mem (hX hA)] with ω hω
    simp only [deviation, mark, hi ω hω, Function.comp_apply, rowError]
  obtain ⟨hI,hC⟩ := normal_rowError hΔ hm h2
  have hr : Integrable (rowError R i Δ) ((Q.restrict (X ⁻¹' A)).map Z) := by
    rw [hξ]
    exact hI.smul_measure (measure_ne_top _ _)
  refine ⟨(hr.comp_measurable hz.measurable).congr he.symm, ?_⟩
  rw [integral_congr_ae he, ← hC]
  change (∫ ω in X ⁻¹' A, rowError R i Δ (Z ω) ∂Q) = _
  rw [← integral_map hz.measurable.aemeasurable hr.aestronglyMeasurable,
    hξ, integral_smul_measure, smul_eq_mul]

variable [StandardBorelSpace S] [Nonempty S]

theorem past_rowLaw (R : ι → ProbabilityMeasure (ℝ × S)) (hL : Measurable L)
    (hX : Measurable X) (hz : MeasurePreserving Z Q (normal : Measure ℝ))
    (h : IndepFun X Z Q) (hA : MeasurableSet A) (hi : ∀ ω ∈ X ⁻¹' A, L ω = i) :
    ((Q ⊗ₘ append R hL hz.measurable).restrict (Prod.fst ⁻¹' (X ⁻¹' A))).map
      (fun z ↦ (mark R L Z z.1,z.2)) = Q (X ⁻¹' A) • (R i : Measure (ℝ × S)) :=
  appended_row R hL hz.measurable (hX hA) hi (restricted_normal hz h hA)

end LSV.Glue
