module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-!
# §6. Identifying a conditional expectation by its finite rows

The measurable history X need not be finite. Only the selector l(X)
for the current node and label is finite.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace LSV.Glue

variable {Ω E ι : Type*} [MeasurableSpace Ω] [mE : MeasurableSpace E]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {X : Ω → E} {l : E → ι}
    {f : Ω → ℝ} {c : ι → ℝ}

def RowMean (Q : Measure Ω) (X : Ω → E) (l : E → ι) (f : Ω → ℝ) (c : ι → ℝ) : Prop :=
  ∀ (i : ι) (A : Set E), MeasurableSet A → (∀ x ∈ A, l x = i) →
    IntegrableOn f (X ⁻¹' A) Q ∧
    (∫ ω in X ⁻¹' A, f ω ∂Q) = (Q (X ⁻¹' A)).toReal * c i

lemma RowMean.transfer (h : RowMean Q X l f c) (hX : Measurable X) (hl : Measurable l)
    {A : Set E} (hA : MeasurableSet A) :
    IntegrableOn f (X ⁻¹' A) Q ∧ IntegrableOn (fun ω ↦ c (l (X ω))) (X ⁻¹' A) Q ∧
    (∫ ω in X ⁻¹' A, f ω ∂Q) = ∫ ω in X ⁻¹' A, c (l (X ω)) ∂Q := by
  let B := fun i ↦ A ∩ (l ⁻¹' {i})
  let D := fun i ↦ X ⁻¹' B i
  have hm (i) : MeasurableSet (B i) := hA.inter (hl (measurableSet_singleton i))
  have hm' (i) : MeasurableSet (D i) := hX (hm i)
  have hd (i) (ω) (hω : ω ∈ D i) : l (X ω) = i := hω.2
  have hI (i) : IntegrableOn f (D i) Q := (h i (B i) (hm i) (fun _ hω ↦ hω.2)).1
  have hc (i) : (fun ω ↦ c (l (X ω))) =ᵐ[Q.restrict (D i)] (fun _ ↦ c i) :=
    ae_restrict_of_forall_mem (hm' i) (fun ω hω ↦ congrArg c (hd _ _ hω))
  have hJ (i) : IntegrableOn (fun ω ↦ c (l (X ω))) (D i) Q :=
    (integrable_const _).congr (hc i).symm
  have hu : (⋃ i, D i) = X ⁻¹' A := by
    ext ω
    simp only [D, B, mem_iUnion, mem_preimage, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun ⟨_,hω,_⟩ ↦ hω, fun hω ↦ ⟨_,hω,rfl⟩⟩
  have hdis : Pairwise (fun i j ↦ Disjoint (D i) (D j)) := by
    intro i j hij
    exact disjoint_left.mpr fun ω hi hj ↦ hij ((hd i ω hi).symm.trans (hd j ω hj))
  rw [← hu]
  refine ⟨integrableOn_finite_iUnion.mpr hI,integrableOn_finite_iUnion.mpr hJ,?_⟩
  rw [integral_iUnion_fintype hm' hdis hI,integral_iUnion_fintype hm' hdis hJ]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_congr_ae (hc i), setIntegral_const, smul_eq_mul, Measure.real_def]
  exact (h i (B i) (hm i) (fun _ hω ↦ hω.2)).2

theorem RowMean.conditional (h : RowMean Q X l f c) (hX : Measurable X)
    (hl : Measurable l) :
    Integrable f Q ∧ Q[f | mE.comap X] =ᵐ[Q] (fun ω ↦ c (l (X ω))) := by
  have hI : Integrable f Q := by simpa using (h.transfer hX hl MeasurableSet.univ).1
  have hg : Measurable[mE.comap X] (fun ω ↦ c (l (X ω))) :=
    (measurable_of_countable c).comp (hl.comp (comap_measurable X))
  refine ⟨hI, (ae_eq_condExp_of_forall_setIntegral_eq (measurable_iff_comap_le.mp hX)
    hI ?_ ?_ hg.aestronglyMeasurable).symm⟩
  · rintro _ ⟨A,hA,rfl⟩ _
    exact (h.transfer hX hl hA).2.1
  · rintro _ ⟨A,hA,rfl⟩ _
    exact (h.transfer hX hl hA).2.2.symm

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι] [IsProbabilityMeasure Q] in
lemma RowMean.pullback {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} {D : Ω' → Ω}
    (h : RowMean Q X l f c) (hX : Measurable X) (hD : MeasurePreserving D P Q) :
    RowMean P (X ∘ D) l (f ∘ D) c := by
  intro i A hA hi
  have hr : (P.restrict (D ⁻¹' (X ⁻¹' A))).map D = Q.restrict (X ⁻¹' A) := by
    rw [← Measure.restrict_map hD.measurable (hX hA), hD.map_eq]
  obtain ⟨hI,hC⟩ := h i A hA hi
  have hf : Integrable f ((P.restrict (D ⁻¹' (X ⁻¹' A))).map D) := hr.symm ▸ hI
  refine ⟨hf.comp_measurable hD.measurable,?_⟩
  change (∫ ω in D ⁻¹' (X ⁻¹' A), f (D ω) ∂P) =
    (P (D ⁻¹' (X ⁻¹' A))).toReal * c i
  rw [← integral_map hD.measurable.aemeasurable hf.aestronglyMeasurable,
    hr,hD.measure_preimage (hX hA).nullMeasurableSet]
  exact hC

end LSV.Glue
