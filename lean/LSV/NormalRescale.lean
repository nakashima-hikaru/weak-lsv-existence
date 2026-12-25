module

public import LSV.NormalCompensation

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped unitInterval
namespace LSV.NormalStep

lemma continuous_fill {X W : I → ℝ} (hX : IsCadlag X) (hW : Continuous W) (t : I) :
    (X t + W t) - Function.leftLim (fun s ↦ X s + W s) t =
      X t - Function.leftLim X t := by
  by_cases h0 : 𝓝[<] t = ⊥
  · simp [leftLim_eq_of_eq_bot _ h0]
  have : (𝓝[<] t).NeBot := ⟨h0⟩
  rw [leftLim_eq_of_tendsto ((hX.tendsto_nhdsLT_leftLim t).add
    (show Tendsto W (𝓝[<] t) (𝓝 (W t)) from hW.continuousWithinAt))]
  exact add_sub_add_right_eq_sub _ _ _

lemma div_left {X : I → ℝ} (hX : IsCadlag X) (b : ℝ) (t : I) :
    Function.leftLim (fun s ↦ X s / b) t = Function.leftLim X t / b := by
  by_cases h0 : 𝓝[<] t = ⊥
  · simp [leftLim_eq_of_eq_bot _ h0]
  have : (𝓝[<] t).NeBot := ⟨h0⟩
  exact leftLim_eq_of_tendsto ((hX.tendsto_nhdsLT_leftLim t).div_const _)

theorem rescale_row {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration I m} {X : I → Ω → ℝ} {Δ e : ℝ} (hΔ : 0 < Δ)
    (h0 : ∀ᵐ ω ∂P, X 0 ω = 0) (hX : Martingale X ℱ P)
    (hB : Martingale (fun t ω ↦ X t ω ^ 2 - Δ * (t:ℝ)) ℱ P)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ X t ω))
    (hj : ∀ᵐ ω ∂P, ∀ t : I, |X t ω - Function.leftLim (fun v ↦ X v ω) t| ≤ e) :
    SmallJumps (fun t ω ↦ X t ω / √Δ) ℱ P (e / √Δ) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · filter_upwards [h0] with ω h using by simp [h]
  · convert hX.smul (√Δ)⁻¹ using 1
    funext t ω
    simp [div_eq_mul_inv,mul_comm]
  · convert hB.smul Δ⁻¹ using 1
    funext t ω
    simp only [Pi.smul_apply,smul_eq_mul,div_pow,Real.sq_sqrt hΔ.le]
    field_simp
  · filter_upwards [hc] with ω h
    exact h.continuous_comp (continuous_id.div_const _)
  · filter_upwards [hc,hj] with ω h j t
    rw [div_left h,← sub_div,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (j t) (Real.sqrt_nonneg _)

end LSV.NormalStep
