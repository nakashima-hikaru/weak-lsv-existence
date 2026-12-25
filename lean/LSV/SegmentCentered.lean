module

public import LSV.SegmentFuture
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section

/-!
# §6. An integrable centered variable through a history-dependent kernel
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace LSV.Glue
variable {Ω Γ E S : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    [mE : MeasurableSpace E] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {X : Ω → E} {f : Ω → ℝ} {D : Γ → Ω}

/-- Vanishing conditional mean against the observed history. -/
def Centered (P : Measure Ω) (X : Ω → E) (f : Ω → ℝ) : Prop :=
  Integrable f P ∧ ∀ A : Set E, MeasurableSet A → (∫ ω in X ⁻¹' A, f ω ∂P) = 0

lemma Centered.cond (hc : Centered P X f) (hX : Measurable X) :
    P[f | mE.comap X] =ᵐ[P] 0 := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (measurable_iff_comap_le.mp hX) hc.1
    (fun _ _ _ ↦ integrable_zero _ _ _) ?_ stronglyMeasurable_zero.aestronglyMeasurable
  rintro _ ⟨A,hA,rfl⟩ _
  rw [hc.2 A hA]
  simp

lemma Centered.weight (hc : Centered P X f) (hX : Measurable X)
    {w : E → ℝ} (hw : Measurable w) (hb : ∀ x, ‖w x‖ ≤ 1) :
    (∫ ω, w (X ω) * f ω ∂P) = 0 := by
  have hm : StronglyMeasurable[mE.comap X] (w ∘ X) :=
    (hw.comp (comap_measurable X)).stronglyMeasurable
  have he := condExp_stronglyMeasurable_mul_of_bound (measurable_iff_comap_le.mp hX)
    hm hc.1 1 (Eventually.of_forall (fun ω ↦ hb (X ω)))
  change (∫ ω, ((w ∘ X) * f) ω ∂P) = 0
  rw [← integral_condExp (measurable_iff_comap_le.mp hX), integral_congr_ae he]
  have hz : ((w ∘ X) * P[f | mE.comap X]) =ᵐ[P] 0 := by
    filter_upwards [hc.cond hX] with ω hω
    simp [hω]
  rw [integral_congr_ae hz]
  simp

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma centered_iff (hX : Measurable X) (hf : Measurable f)
    (hD : MeasurePreserving D Q P) :
    Centered Q (X ∘ D) (f ∘ D) ↔ Centered P X f := by
  unfold Centered
  rw [hD.integrable_comp hf.aestronglyMeasurable]
  refine and_congr_right fun _ ↦ ?_
  refine forall_congr' fun A ↦ forall_congr' fun hA ↦ ?_
  have he := setIntegral_map (hX hA) hf.aestronglyMeasurable hD.aemeasurable
  rw [hD.map_eq] at he
  rw [he]
  rfl

lemma kernel_weight {κ : Kernel Ω S} [IsMarkovKernel κ] {L : Kernel E S} [IsMarkovKernel L]
    (hX : Measurable X) (hκ : ∀ ω, κ ω = L (X ω))
    (hI : Integrable f P) {A : Set (E × S)} (hA : MeasurableSet A) :
    (∫ z in (fun z : Ω × S ↦ (X z.1,z.2)) ⁻¹' A, (f ∘ Prod.fst) z ∂(P ⊗ₘ κ)) =
    ∫ ω, (L (X ω)).real (Prod.mk (X ω) ⁻¹' A) * f ω ∂P := by
  have hm : Measurable (fun z : Ω × S ↦ (X z.1,z.2)) :=
    (hX.comp measurable_fst).prodMk measurable_snd
  have hj := ((retain_old P κ).integrable_comp hI.aestronglyMeasurable).mpr hI
  rw [← integral_indicator (hm hA),Measure.integral_compProd (hj.indicator (hm hA))]
  apply integral_congr_ae
  refine Eventually.of_forall fun ω ↦ ?_
  have hg : MeasurableSet (Prod.mk (X ω) ⁻¹' A) := measurable_prodMk_left hA
  dsimp only
  rw [hκ ω, ← smul_eq_mul, ← integral_indicator_const (f ω) hg]
  apply integral_congr_ae
  exact Eventually.of_forall fun u ↦ by
    by_cases hu : (X ω,u) ∈ A <;> simp [indicator, hu]

lemma Centered.append {κ : Kernel Ω S} [IsMarkovKernel κ]
    {L : Kernel E S} [IsMarkovKernel L] (hc : Centered P X f)
    (hX : Measurable X) (hκ : ∀ ω, κ ω = L (X ω)) :
    Centered (P ⊗ₘ κ) (fun z ↦ (X z.1,z.2)) (f ∘ Prod.fst) := by
  refine ⟨((retain_old P κ).integrable_comp hc.1.aestronglyMeasurable).mpr hc.1, ?_⟩
  intro A hA
  rw [kernel_weight hX hκ hc.1 hA]
  exact hc.weight hX (w := fun x ↦ (L x).real (Prod.mk x ⁻¹' A))
    (Kernel.measurable_kernel_prodMk_left (κ := L) hA).ennreal_toReal
    (fun x ↦ by rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

omit [IsProbabilityMeasure P] in
lemma Centered.less {F : Type*} [MeasurableSpace F] {r : E → F}
    (hc : Centered P X f) (hr : Measurable r) :
    Centered P (r ∘ X) f :=
  ⟨hc.1, fun _ hA ↦ hc.2 _ (hr hA)⟩

lemma centered_residual (hX : Measurable X) (hI : Integrable f P) :
    Centered P X (f - P[f | mE.comap X]) := by
  refine ⟨hI.sub integrable_condExp, ?_⟩
  intro A hA
  have hm : MeasurableSet[mE.comap X] (X ⁻¹' A) := ⟨A,hA,rfl⟩
  simp only [Pi.sub_apply]
  rw [integral_sub hI.integrableOn integrable_condExp.integrableOn,
    setIntegral_condExp (measurable_iff_comap_le.mp hX) hI hm,sub_self]

end LSV.Glue
