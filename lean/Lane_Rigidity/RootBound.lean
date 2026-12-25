/-
Control the L² error of a volatility and the L¹ error of its
variance by a single L¹ price-drift error on the same law.
-/
module

public import Lane_Rigidity.CutoffLimit

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology
namespace LSV.RateApprox

theorem root_modulus {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b)^2 ≤ |a-b| := by
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [Real.sq_sqrt ha,Real.sq_sqrt hb,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg a)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [Real.sq_sqrt ha,Real.sq_sqrt hb,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg b)]

theorem bracket_diff {x h d l : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hh : 0 ≤ h) (hd : 0 ≤ d) :
    |(1-x+h)*d - max (1-x) 0*l| ≤ |d-l| + h*d := by
  have hx₁ := sub_nonneg.mpr hx.2
  have h0 : 1 - x ≤ 1 := sub_le_self _ hx.1
  rw [max_eq_left hx₁,show (1-x+h)*d - (1-x)*l = (1-x)*(d-l) + h*d by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hx₁,abs_of_nonneg (mul_nonneg hh hd)]
  exact add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) h0) _

def bracketError {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (x d l : E → ℝ) (h : ℝ) :=
  ∫ w, |(1-x w+h)*d w - max (1-x w) 0*l w| ∂μ

def rootError {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (x d l : E → ℝ) (h : ℝ) :=
  ∫ w, (Real.sqrt ((1-x w+h)*d w) - Real.sqrt (max (1-x w) 0*l w))^2 ∂μ

theorem variance_to_drift {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {x d l : E → ℝ} {h : ℝ}
    (mx : Measurable x) (md : Measurable d) (ml : Measurable l)
    (hi : Integrable d μ) (hj : Integrable l μ) (hh : 0 ≤ h)
    (hx : ∀ᵐ w ∂μ, x w ∈ Icc (0:ℝ) 1) (hd : ∀ᵐ w ∂μ, 0 ≤ d w)
    (hl : ∀ w, 0 ≤ l w) :
    rootError μ x d l h ≤ bracketError μ x d l h ∧
    bracketError μ x d l h ≤ (∫ w, |d w - l w| ∂μ) + h * (∫ w, d w ∂μ) := by
  let a (w : E) := (1-x w+h)*d w
  let b (w : E) := max (1-x w) 0 * l w
  have ma : Measurable a := (((measurable_const.sub mx).add measurable_const).mul md)
  have mb : Measurable b := ((measurable_const.sub mx).max measurable_const).mul ml
  have hm : ∀ᵐ w ∂μ, |a w - b w| ≤ |d w - l w| + h * d w := by
    filter_upwards [hx,hd] with w hu hv using bracket_diff hu hh hv
  have ik : Integrable (fun w => |d w - l w|) μ := (hi.sub hj).abs
  have iz : Integrable (fun w => |d w - l w| + h * d w) μ := ik.add (hi.const_mul h)
  have ip : Integrable (fun w => |a w - b w|) μ := by
    apply iz.mono' (continuous_abs.measurable.comp (ma.sub mb)).aestronglyMeasurable
    simpa only [Function.comp_apply,Pi.sub_apply,Real.norm_eq_abs,abs_abs] using hm
  have hs : ∀ᵐ w ∂μ, (Real.sqrt (a w) - Real.sqrt (b w))^2 ≤ |a w - b w| := by
    filter_upwards [hx,hd] with w hu hv
    exact root_modulus (mul_nonneg (add_nonneg (sub_nonneg.mpr hu.2) hh) hv)
      (mul_nonneg (le_max_right _ _) (hl w))
  have isq : Integrable (fun w => (Real.sqrt (a w) - Real.sqrt (b w))^2) μ := by
    apply ip.mono' (((ma.sqrt).sub mb.sqrt).pow_const 2).aestronglyMeasurable
    filter_upwards [hs] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hw
  refine ⟨integral_mono_ae isq ip hs,?_⟩
  have hle := integral_mono_ae ip iz hm
  rw [integral_add ik (hi.const_mul h),integral_const_mul] at hle
  exact hle

end LSV.RateApprox
