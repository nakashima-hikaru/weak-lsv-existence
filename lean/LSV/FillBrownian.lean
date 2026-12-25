module

public import LSV.FillMixed
public import Lane_Identification.Extension
public import TauCeti.Probability.BrownianMotion.Martingale

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TauCeti TauCeti.Probability
open scoped NNReal
namespace LSV.Fill
open Identification
variable {T Ω : Type*} [Preorder T] [m : MeasurableSpace Ω]
variable {ℱ : Filtration T m} (D : Clock ℱ) (P : Measure Ω) [IsProbabilityMeasure P]

theorem joint_measure : Measurable (Function.uncurry gluedWienerProcess) :=
  measurable_uncurry_of_continuous_of_measurable continuous_gluedWienerProcess
    measurable_gluedWienerProcess

theorem square_integral (v : ℝ≥0) :
    (∫ z, gluedWienerProcess v z ^ 2 ∂stdWienerInfinitePi) = (v : ℝ) := by
  have he := tail_brownian.martingale_sq_sub.setIntegral_eq
    (show (0:ℝ≥0) ≤ v from bot_le) (@MeasurableSet.univ _ (tailF 0))
  have hi := (tail_brownian.memLp_eval v (p:=2) (by simp)).integrable_sq
  simp only [setIntegral_univ,gluedWienerProcess_zero,NNReal.coe_zero,zero_pow
    (by decide : (2:ℕ) ≠ 0),sub_zero,integral_zero] at he
  rw [integral_sub hi (integrable_const (v:ℝ)),integral_const] at he
  simpa using sub_eq_zero.mp he.symm

abbrev ext := P.prod stdWienerInfinitePi

def W := noise D gluedWienerProcess

theorem adapted (t : T) : Measurable[joined D tailF t] (W D t) :=
  noise_visible D tailF joint_measure tail_brownian.adapted t

theorem W_meas (t : T) : Measurable (W D t) :=
  (adapted D t).mono ((joined D tailF).le _) le_rfl

theorem C_int (t : T) : Integrable (fun ω ↦ (D.C t ω : ℝ)) P := by
  obtain ⟨b,h⟩ := D.bounded t
  exact (integrable_const b).mono'
    (((D.past t).mono (ℱ.le t) le_rfl).coe_nnreal_real.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (D.C t ω).coe_nonneg]; exact h ω)

theorem W_square_int (t : T) :
    Integrable (fun x ↦ W D t x ^ 2) (ext P) := by
  refine (integrable_prod_iff ((W_meas D t).pow_const 2).aestronglyMeasurable).2
    ⟨ae_of_all _ (fun ω ↦ (tail_brownian.memLp_eval (D.C t ω) (p:=2) (by simp)).integrable_sq),?_⟩
  refine (C_int D P t).congr (ae_of_all _ fun ω ↦ ?_)
  simp only [W,noise,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ)),square_integral]

theorem W_int (t : T) : Integrable (W D t) (ext P) :=
  ((memLp_two_iff_integrable_sq (W_meas D t).aestronglyMeasurable).2
    (W_square_int D P t)).integrable (by norm_num)

theorem W_mart : Martingale (W D) (joined D tailF) (ext P) :=
  noise_mart D joint_measure tail_brownian.martingale (W_int D P)

theorem W_bracket : Martingale (fun t (x : Ω × TailSpace) ↦ W D t x ^ 2 - (D.C t x.1 : ℝ))
    (joined D tailF) (ext P) := by
  refine noise_mart D (W:=fun t z ↦ gluedWienerProcess t z ^ 2 - (t:ℝ)) ?_
    tail_brownian.martingale_sq_sub ?_
  · exact (joint_measure.pow_const 2).sub measurable_fst.coe_nnreal_real
  · exact fun t ↦ (W_square_int D P t).sub ((C_int D P t).comp_fst _)

end LSV.Fill
