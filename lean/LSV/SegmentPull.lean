module

public import LSV.RowMean

@[expose] public section

/-!
# §6. Pullback along the projection keeping the complete prefix
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace LSV.Glue

variable {Ω E ι : Type*} [MeasurableSpace Ω] [mE : MeasurableSpace E]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {X : Ω → E} {l : E → ι}
    {f : Ω → ℝ} {c : ι → ℝ}

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι] in
lemma RowMean.of_conditional (hX : Measurable X)
    (hI : Integrable f Q)
    (hc : Q[f | mE.comap X] =ᵐ[Q] (fun ω ↦ c (l (X ω)))) :
    RowMean Q X l f c := by
  intro i A hA hi
  refine ⟨hI.integrableOn,?_⟩
  have hm : MeasurableSet[mE.comap X] (X ⁻¹' A) := ⟨A,hA,rfl⟩
  have he : Q[f | mE.comap X] =ᵐ[Q.restrict (X ⁻¹' A)] fun _ ↦ c i := by
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem (hX hA)] with ω hω hA'
    rw [hω,hi (X ω) hA']
  rw [← setIntegral_condExp (measurable_iff_comap_le.mp hX) hI hm, integral_congr_ae he,
    setIntegral_const, Measure.real_def, smul_eq_mul]

theorem conditional_pull {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
    [IsProbabilityMeasure P] {D : Ω' → Ω}
    (hX : Measurable X) (hl : Measurable l) (hD : MeasurePreserving D P Q)
    (hc : Integrable f Q ∧ Q[f | mE.comap X] =ᵐ[Q] (fun ω ↦ c (l (X ω)))) :
    Integrable (f ∘ D) P ∧ P[f ∘ D | mE.comap (X ∘ D)] =ᵐ[P]
      (fun ω ↦ c (l (X (D ω)))) := by
  have h := RowMean.of_conditional (l := l) (c := c) hX hc.1 hc.2
  exact (h.pullback hX hD).conditional (hX.comp hD.measurable) hl

end LSV.Glue
