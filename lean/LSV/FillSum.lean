module

public import LSV.FillBrownian

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TauCeti TauCeti.Probability
open scoped NNReal
namespace LSV.Fill
open Identification
variable {T Ω : Type*} [Preorder T] [m : MeasurableSpace Ω]
variable {ℱ : Filtration T m} (D : Clock ℱ) (P : Measure Ω) [IsProbabilityMeasure P]

variable {D P}
theorem W_mixed (D : Clock ℱ) {X : T → Ω → ℝ} (hX : Martingale X ℱ P)
    (hsi : ∀ t, Integrable (fun ω ↦ X t ω ^ 2) P) :
    Martingale (fun t (x : Ω × TailSpace) ↦ X t x.1 * W D t x) (joined D tailF) (ext P) := by
  refine mixed_mart D joint_measure tail_brownian.martingale hX ?_
  intro s t
  exact mixed_int (((hX.1 s).measurable.mono (ℱ.le s) le_rfl).comp measurable_fst)
    (W_meas D t) ((hsi s).comp_fst _) (W_square_int D P t)

def plus (D : Clock ℱ) (X : T → Ω → ℝ) (t : T) (x : Ω × TailSpace) := X t x.1 + W D t x

theorem plus_mart (D : Clock ℱ) {X : T → Ω → ℝ} (hX : Martingale X ℱ P) :
    Martingale (plus D X) (joined D tailF) (ext P) :=
  (first_mart D tailF _ hX).add (W_mart D P)

theorem plus_bracket (D : Clock ℱ) {X : T → Ω → ℝ} (hX : Martingale X ℱ P)
    {b : T → ℝ} (hb : Martingale
      (fun t ω ↦ X t ω ^ 2 - (b t - (D.C t ω : ℝ))) ℱ P) :
    Martingale (fun t (x : Ω × TailSpace) ↦ (plus D X t x) ^ 2 - b t)
      (joined D tailF) (ext P) := by
  have hi : ∀ t, Integrable (fun ω ↦ X t ω ^ 2) P := by
    intro t
    refine ((hb.integrable t).add ((integrable_const (b t)).sub (C_int D P t))).congr ?_
    exact ae_of_all _ fun ω ↦ sub_add_cancel _ _
  convert ((first_mart D tailF _ hb).add (W_bracket D P)).add ((W_mixed D hX hi).smul 2) using 1
  funext t x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,plus]
  ring

theorem plus_cross (D : Clock ℱ) {X Y A : T → Ω → ℝ} (hX : Martingale X ℱ P)
    (hsi : ∀ t, Integrable (fun ω ↦ X t ω ^ 2) P)
    (hXY : Martingale (fun t ω ↦ X t ω * Y t ω - A t ω) ℱ P) :
    Martingale (fun t (x : Ω × TailSpace) ↦ X t x.1 * plus D Y t x - A t x.1)
      (joined D tailF) (ext P) := by
  convert (first_mart D tailF _ hXY).add (W_mixed D hX hsi) using 1
  funext t x
  simp only [Pi.add_apply,plus]
  ring

end LSV.Fill
