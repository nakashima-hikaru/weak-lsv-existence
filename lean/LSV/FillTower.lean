module

public import LSV.FillClock
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal
namespace LSV.Fill
variable {T Ω Z : Type*} [Preorder T] [m : MeasurableSpace Ω] [m' : MeasurableSpace Z]
variable {ℱ : Filtration T m} (D : Clock ℱ) (𝒢 : Filtration ℝ≥0 m')
variable {P : Measure Ω} {Q : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem first_tower {A : Set (Ω × Z)} (hA : MeasurableSet A) {f : Ω → ℝ}
    (hi : Integrable f P) :
    (∫ x in A, f x.1 ∂P.prod Q) = ∫ z, ∫ ω in {ω | (ω,z) ∈ A}, f ω ∂P ∂Q := by
  rw [← integral_indicator hA,integral_prod_symm _ ((hi.comp_fst Q).indicator hA)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  have hz : MeasurableSet {ω | (ω,z) ∈ A} := hA.preimage (measurable_id'.prodMk measurable_const)
  dsimp only
  rw [← integral_indicator hz]
  rfl

theorem second_tower {A : Set (Ω × Z)} (hA : MeasurableSet A) {f : Ω × Z → ℝ}
    (hi : Integrable f (P.prod Q)) :
    (∫ x in A, f x ∂P.prod Q) = ∫ ω, ∫ z in {z | (ω,z) ∈ A}, f (ω,z) ∂Q ∂P := by
  rw [← integral_indicator hA,integral_prod _ (hi.indicator hA)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  have hz : MeasurableSet {z | (ω,z) ∈ A} := hA.preimage (measurable_const.prodMk measurable_id')
  dsimp only
  rw [← integral_indicator hz]
  rfl

theorem first_mart (Q : Measure Z) [IsProbabilityMeasure Q] {X : T → Ω → ℝ}
    (h : Martingale X ℱ P) :
    Martingale (fun t (x : Ω × Z) ↦ X t x.1) (joined D 𝒢) (P.prod Q) := by
  refine Arrows.martingale_set
    (fun t ↦ (h.1 t).measurable.comp (first_visible D 𝒢 t))
    (fun t ↦ (h.integrable t).comp_fst Q) ?_
  intro s t hst A hA
  rw [first_tower hA.1 (h.integrable s), first_tower hA.1 (h.integrable t)]
  exact integral_congr_ae (ae_of_all _ fun z ↦ h.setIntegral_eq hst (hA.2.1 z))

variable {𝒢}

theorem noise_mart {W : ℝ≥0 → Z → ℝ} (hm : Measurable (Function.uncurry W))
    (hW : Martingale W 𝒢 Q)
    (hi : ∀ t, Integrable (noise D W t) (P.prod Q)) :
    Martingale (noise D W) (joined D 𝒢) (P.prod Q) := by
  refine Arrows.martingale_set (noise_visible D 𝒢 hm (fun t ↦ (hW.1 t).measurable)) hi ?_
  intro s t hst A hA
  rw [second_tower hA.1 (hi s), second_tower hA.1 (hi t)]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ hW.setIntegral_eq (D.mono ω hst) (hA.2.2 ω))

theorem pull_past {X : T → Ω → ℝ} (hX : Martingale X ℱ P) {s t : T} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) {g : Ω → ℝ} (hg : Measurable[ℱ s] g)
    (hi : Integrable (X t * g) P) :
    (∫ ω in A, X s ω * g ω ∂P) = ∫ ω in A, X t ω * g ω ∂P := by
  have he := condExp_mul_of_stronglyMeasurable_right hg.stronglyMeasurable hi (hX.integrable t)
  change _ = ∫ ω in A, (X t * g) ω ∂P
  rw [← setIntegral_condExp (ℱ.le s) hi hA]
  refine setIntegral_congr_ae (ℱ.le s A hA) ?_
  filter_upwards [he,hX.condExp_ae_eq hst] with ω h1 h2 _
  rw [h1,Pi.mul_apply,h2]

end LSV.Fill
