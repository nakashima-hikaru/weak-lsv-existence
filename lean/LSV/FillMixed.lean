module

public import LSV.FillTower

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal
namespace LSV.Fill
variable {T Ω Z : Type*} [Preorder T] [m : MeasurableSpace Ω] [m' : MeasurableSpace Z]
variable {ℱ : Filtration T m} (D : Clock ℱ) (𝒢 : Filtration ℝ≥0 m')
variable {P : Measure Ω} {Q : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

variable {𝒢}
theorem mixed_mart {W : ℝ≥0 → Z → ℝ} (hm : Measurable (Function.uncurry W))
    (hW : Martingale W 𝒢 Q) {X : T → Ω → ℝ} (hX : Martingale X ℱ P)
    (hi : ∀ s t, Integrable (fun x : Ω × Z ↦ X s x.1 * noise D W t x) (P.prod Q)) :
    Martingale (fun t (x : Ω × Z) ↦ X t x.1 * noise D W t x) (joined D 𝒢) (P.prod Q) := by
  have hZ := noise_visible D 𝒢 hm (fun t ↦ (hW.1 t).measurable)
  have hL := first_mart D 𝒢 Q hX
  refine Arrows.martingale_set
    (fun t ↦ (hL.1 t).measurable.mul (hZ t)) (fun t ↦ hi t t) ?_
  intro s t hst A hA
  refine (pull_past hL hst hA (hZ s) (hi t s)).trans ?_
  rw [second_tower hA.1 (hi t s), second_tower hA.1 (hi t t)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only [noise]
  rw [integral_const_mul, integral_const_mul,hW.setIntegral_eq (D.mono ω hst) (hA.2.2 ω)]

omit [IsProbabilityMeasure P] in
theorem mixed_int {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable (fun ω ↦ f ω ^ 2) P) (hgi : Integrable (fun ω ↦ g ω ^ 2) P) :
    Integrable (fun ω ↦ f ω * g ω) P := by
  refine (hfi.add hgi).mono' (hf.mul hg).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs,abs_mul,Pi.add_apply]
  nlinarith [sq_abs (f ω),sq_abs (g ω),sq_nonneg (|f ω| - |g ω|)]

end LSV.Fill
