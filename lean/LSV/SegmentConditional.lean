module

public import LSV.RowMean
public import LSV.SegmentRows

@[expose] public section

/-!
# §6. Conditional law and quantitative mean square coupling bound

Expectations are conditional on the full history observable X, including
all past chain segments and the available base history. No condition on
the distribution of the selected row is imposed.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace LSV.Glue
open TerminalLaw
variable {ι Ω S E : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [mE : MeasurableSpace E]
  {Q : Measure Ω} [IsProbabilityMeasure Q]
  [MeasurableSpace ι] [Fintype ι] [MeasurableSingletonClass ι]
  {R : ι → ProbabilityMeasure (ℝ × S)} {l : E → ι} {Z : Ω → ℝ} {X : Ω → E} {Δ : ℝ}
  [StandardBorelSpace S] [Nonempty S]

theorem conditional_rowLaw (R : ι → ProbabilityMeasure (ℝ × S)) (hl : Measurable l)
    (hX : Measurable X) (hz : MeasurePreserving Z Q (normal : Measure ℝ))
    (h : IndepFun X Z Q) {ψ : ℝ × S → ℝ} (hψ : Measurable ψ)
    (hI : ∀ i, Integrable ψ (R i : Measure (ℝ × S))) :
    let P := Q ⊗ₘ append R (hl.comp hX) hz.measurable
    let f := fun z : Ω × S ↦ ψ (mark R (l ∘ X) Z z.1,z.2)
    Integrable f P ∧ P[f | mE.comap (X ∘ Prod.fst)] =ᵐ[P]
      (fun z ↦ ∫ a, ψ a ∂(R (l (X z.1)) : Measure (ℝ × S))) := by
  let P := Q ⊗ₘ append R (hl.comp hX) hz.measurable
  let T := fun z : Ω × S ↦ (mark R (l ∘ X) Z z.1,z.2)
  have ht : Measurable T :=
    ((mark_meas R (hl.comp hX) hz.measurable).comp measurable_fst).prodMk measurable_snd
  refine RowMean.conditional (Q := P) (f := ψ ∘ T) (X := X ∘ Prod.fst)
    (c := fun i ↦ ∫ a, ψ a ∂(R i : Measure (ℝ × S))) ?_ (hX.comp measurable_fst) hl
  intro i A hA hi
  have hr : (P.restrict ((X ∘ Prod.fst) ⁻¹' A)).map T =
      Q (X ⁻¹' A) • (R i : Measure (ℝ × S)) :=
    past_rowLaw R (hl.comp hX) hX hz h hA (fun ω hω ↦ hi (X ω) hω)
  have hp : P ((X ∘ Prod.fst) ⁻¹' A) = Q (X ⁻¹' A) :=
    (retain_old Q _).measure_preimage (hX hA).nullMeasurableSet
  have hf : Integrable ψ ((P.restrict ((X ∘ Prod.fst) ⁻¹' A)).map T) := by
    rw [hr]
    exact (hI i).smul_measure (measure_ne_top _ _)
  refine ⟨hf.comp_measurable ht, ?_⟩
  simp only [Function.comp_apply]
  rw [← integral_map ht.aemeasurable hψ.aestronglyMeasurable, hr,
    integral_smul_measure, smul_eq_mul, hp]

theorem conditional_error (hl : Measurable l)
    (hX : Measurable X) (hz : MeasurePreserving Z Q (normal : Measure ℝ))
    (h : IndepFun X Z Q) (hΔ : 0 < Δ) {μ : ι → ProbabilityMeasure ℝ}
    (hm : ∀ i, MeasurePreserving (fun z ↦ z / √Δ) (terminal R i : Measure ℝ) (μ i : Measure ℝ))
    (h2 : ∀ i, unitSecond (μ i)) :
    let P := Q ⊗ₘ append R (hl.comp hX) hz.measurable
    let f := deviation R (l ∘ X) Z Δ ∘ Prod.fst (β := S)
    Integrable f P ∧ P[f | mE.comap (X ∘ Prod.fst)] =ᵐ[P]
      (fun z ↦ Δ * cost (μ (l (X z.1)))) := by
  have ht : RowMean Q X l (deviation R (l ∘ X) Z Δ) (fun i ↦ Δ * cost (μ i)) := by
    intro i A hA hi
    exact past_rowError hΔ (hm i) (h2 i) hX hz h hA (fun ω hω ↦ hi (X ω) hω)
  exact (ht.pullback hX (retain_old Q (append R (hl.comp hX) hz.measurable))).conditional
    (hX.comp measurable_fst) hl

/-- Conditional coupling error in §6 for the whole selected family. -/
theorem conditional_error_bound (hl : Measurable l)
    (hX : Measurable X) (hz : MeasurePreserving Z Q (normal : Measure ℝ))
    (h : IndepFun X Z Q) (hΔ : 0 < Δ) {μ : ι → ProbabilityMeasure ℝ}
    (hm : ∀ i, MeasurePreserving (fun z ↦ z / √Δ) (terminal R i : Measure ℝ) (μ i : Measure ℝ))
    (h2 : ∀ i, unitSecond (μ i)) {ε : ℝ} (hε : ∀ i, cost (μ i) ≤ ε) :
    let P := Q ⊗ₘ append R (hl.comp hX) hz.measurable
    let f := deviation R (l ∘ X) Z Δ ∘ Prod.fst (β := S)
    Integrable f P ∧ ∀ᵐ z ∂P, P[f | mE.comap (X ∘ Prod.fst)] z ≤ Δ * ε := by
  obtain ⟨hI,hc⟩ := conditional_error hl hX hz h hΔ hm h2
  refine ⟨hI, ?_⟩
  filter_upwards [hc] with z hz'
  rw [hz']
  exact mul_le_mul_of_nonneg_left (hε _) hΔ.le

/-- A future increment stays independent when the selected row and
current standardized increment are read from the then-available history.
One can apply this separately at every later grid boundary. -/
theorem after_append {F : Type*} [MeasurableSpace F] {W : Ω → F}
    (R : ι → ProbabilityMeasure (ℝ × S)) (hX : Measurable X) (hW : Measurable W)
    (hf : IndepFun X W Q) {L : Ω → ι} (hL : Measurable L) (hZ : Measurable Z)
    {z : E → ℝ} (hl : Measurable l) (hz : Measurable z)
    (eL : ∀ ω, L ω = l (X ω)) (eZ : ∀ ω, Z ω = z (X ω)) :
    IndepFun (fun p : Ω × S ↦ (X p.1,p.2)) (fun p ↦ W p.1)
      (Q ⊗ₘ append R hL hZ) := by
  apply future_indep hX hW hf (L := append R hl hz)
  intro ω
  change rowKernel R (L ω) (draw R (L ω) (Z ω)) =
    rowKernel R (l (X ω)) (draw R (l (X ω)) (z (X ω)))
  rw [eL,eZ]

end LSV.Glue
