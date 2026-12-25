module

public import Mathlib.Probability.Kernel.CondDistrib
public import LSV.QuantileCoupling

@[expose] public section

/-! # §6. Conditional gluing at one deterministic interval -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace LSV.Glue

variable {Ω S E B : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  [MeasurableSpace E] [MeasurableSpace B]
  {Q : Measure Ω} [IsFiniteMeasure Q] {κ : Kernel Ω S} [IsMarkovKernel κ]

lemma retain_old (Q : Measure Ω) [IsFiniteMeasure Q] (κ : Kernel Ω S) [IsMarkovKernel κ] :
    MeasurePreserving Prod.fst (Q ⊗ₘ κ) Q :=
  ⟨measurable_fst,Measure.fst_compProd _ _⟩

lemma restrict_old {A : Set Ω} (hA : MeasurableSet A) :
    (Q ⊗ₘ κ).restrict (Prod.fst ⁻¹' A) = Q.restrict A ⊗ₘ κ := by
  ext V hV
  rw [Measure.restrict_apply hV, Measure.compProd_apply (hV.inter (measurable_fst hA)),
    Measure.compProd_apply hV, ← lintegral_indicator hA]
  apply lintegral_congr
  intro ω
  by_cases ha : ω ∈ A
  · rw [indicator_of_mem ha, show (Prod.mk ω ⁻¹' (V ∩ Prod.fst ⁻¹' A)) =
        (Prod.mk ω ⁻¹' V) by ext; simp [ha]]
  · rw [indicator_of_notMem ha, show (Prod.mk ω ⁻¹' (V ∩ Prod.fst ⁻¹' A)) =
        (∅ : Set S) by ext; simp [ha], measure_empty]

lemma push_mark {X : Ω → E} (hX : Measurable X) {L : Kernel E S} [IsMarkovKernel L]
    (hL : ∀ᵐ ω ∂Q, κ ω = L (X ω)) :
    (Q ⊗ₘ κ).map (fun z ↦ (X z.1,z.2)) = (Q.map X) ⊗ₘ L := by
  ext V hV
  have hm : Measurable (fun z : Ω × S ↦ (X z.1,z.2)) :=
    (hX.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply hm hV, Measure.compProd_apply (hm hV), Measure.compProd_apply hV,
    lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := L) hV) hX]
  apply lintegral_congr_ae
  filter_upwards [hL] with ω hω
  rw [hω]
  rfl

/-- On any past event A where one row is used, the segment and
terminal mark have exactly their prescribed joint law, with mass Q(A).
No division by a possibly zero event probability is used. -/
theorem segment_law [StandardBorelSpace S] [Nonempty S]
    {A : Set Ω} (hA : MeasurableSet A) {X : Ω → E} (hX : Measurable X)
    {R : Measure B} [IsProbabilityMeasure R]
    {Y : B → S} {T : B → E} (hY : Measurable Y) (hT : Measurable T)
    (hξ : (Q.restrict A).map X = Q A • R.map T)
    (hκ : ∀ ω ∈ A, κ ω = condDistrib Y T R (X ω)) :
    ((Q ⊗ₘ κ).restrict (Prod.fst ⁻¹' A)).map (fun z ↦ (X z.1,z.2)) =
      Q A • R.map (fun a ↦ (T a,Y a)) := by
  rw [restrict_old hA, push_mark hX (L := condDistrib Y T R)
    (ae_restrict_of_forall_mem hA hκ), hξ, Measure.compProd_smul_left,
    compProd_map_condDistrib hT.aemeasurable hY.aemeasurable]

lemma segment_test [StandardBorelSpace S] [Nonempty S]
    {A : Set Ω} (hA : MeasurableSet A) {X : Ω → E} (hX : Measurable X)
    {R : Measure B} [IsProbabilityMeasure R]
    {Y : B → S} {T : B → E} (hY : Measurable Y) (hT : Measurable T)
    (hξ : (Q.restrict A).map X = Q A • R.map T)
    (hκ : ∀ ω ∈ A, κ ω = condDistrib Y T R (X ω))
    {f : E × S → ℝ} (hf : Measurable f) :
    (∫ z in Prod.fst ⁻¹' A, f (X z.1,z.2) ∂(Q ⊗ₘ κ)) =
      (Q A).toReal * ∫ a, f (T a,Y a) ∂R := by
  have he := segment_law hA hX hY hT hξ hκ
  have hm : Measurable (fun z : Ω × S ↦ (X z.1,z.2)) :=
    (hX.comp measurable_fst).prodMk measurable_snd
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, he,
    integral_smul_measure, integral_map (hT.prodMk hY).aemeasurable hf.aestronglyMeasurable]
  rfl

end LSV.Glue
