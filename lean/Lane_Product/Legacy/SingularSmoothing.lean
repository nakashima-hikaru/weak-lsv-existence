/- Forward-window auxiliary proof.
   Its use in the main proof is restricted to the upper bound for the narrowly continuous
   cumulative functions in §8, not to the full Radon assertion in §3. -/
/-
Section 2: convolution of a singular measure with a shrinking, normalized
nonnegative kernel tends to zero in measure. No uniform bound on the heights
of the kernels and no differentiation in anisotropic rectangles is used.
-/
module

public import Lane_Product.Legacy.Translation
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace LSV.ProductMeasure.Smoothing
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure E}
  [μ.IsAddRightInvariant] [SFinite μ] {ξ : Measure E} [IsFiniteMeasure ξ]

/-- Positive probability kernels, with a support radius that shrinks to zero. -/
structure Mollifier (μ : Measure E) where
  K : ℕ → E → ℝ
  r : ℕ → ℝ
  measurable : ∀ j, Measurable (K j)
  nonneg : ∀ j x, 0 ≤ K j x
  integrable : ∀ j, Integrable (K j) μ
  unit : ∀ j, (∫ x, K j x ∂μ) = 1
  supp : ∀ j x, r j < dist x 0 → K j x = 0
  shrinks : Tendsto r atTop (𝓝 0)

namespace Mollifier
variable (k : Mollifier μ)

theorem integral_smooth (j : ℕ) :
    (∫ x, smooth ξ (k.K j) x ∂μ) = ξ.real univ := by
  unfold smooth
  rw [integral_integral_swap (f := fun x t => k.K j (x-t))
      (translation_joint ξ (k.measurable j) (k.integrable j))]
  simp_rw [integral_sub_right_eq_self (k.K j), k.unit j]
  simp

omit [BorelSpace E] [SecondCountableTopology E] [μ.IsAddRightInvariant] [SFinite μ] [IsFiniteMeasure ξ] in
theorem smooth_nonneg (j : ℕ) (x : E) : 0 ≤ smooth ξ (k.K j) x :=
  integral_nonneg fun _ => k.nonneg _ _

theorem smooth_markov (j : ℕ) (ε : ℝ) :
    ENNReal.ofReal ε * μ {x | ε ≤ smooth ξ (k.K j) x} ≤ ξ univ := by
  have hi : Integrable (smooth ξ (k.K j)) μ :=
    (translation_joint ξ (k.measurable j) (k.integrable j)).integral_prod_left

  have hb := mul_meas_ge_le_lintegral₀ hi.aemeasurable.ennreal_ofReal (ENNReal.ofReal ε)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => k.smooth_nonneg j x),
    k.integral_smooth,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top ξ univ)] at hb
  refine le_trans ?_ hb
  gcongr
  exact fun hx => ENNReal.ofReal_le_ofReal hx

omit [BorelSpace E] [SecondCountableTopology E] [μ.IsAddRightInvariant] [SFinite μ] [IsFiniteMeasure ξ] in
theorem outside (j : ℕ) {C : Set E} {x : E} (hx : x ∉ Metric.cthickening (k.r j) C) :
    smooth ξ (k.K j) x = smooth (ξ.restrict Cᶜ) (k.K j) x := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  apply k.supp
  rw [dist_zero_right,← dist_eq_norm]
  exact lt_of_not_ge fun hxy => hx
    (Metric.mem_cthickening_of_dist_le x y (k.r j) C (not_not.mp hy) hxy)

/-- The singular part vanishes, even for infinite ambient Haar measure. -/
theorem singular [ProperSpace E] [IsLocallyFiniteMeasure μ] [ξ.InnerRegularCompactLTTop]
    (hs : μ.MutuallySingular ξ) :
    TendstoInMeasure μ (fun j => smooth ξ (k.K j)) atTop (fun _ => 0) := by
  obtain ⟨A,hA,hμA,hξA⟩ := hs
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have he := ENNReal.ofReal_pos.mpr hε
  have hd : 0 < δ/2 := ENNReal.div_pos_iff.mpr ⟨hδ.ne',ENNReal.ofNat_ne_top⟩
  obtain ⟨C,hCA,hC,hC'⟩ := hA.exists_isCompact_sdiff_lt (measure_ne_top ξ A)
    (mul_ne_zero he.ne' hd.ne')
  have hμC := measure_mono_null hCA hμA
  have htail : ξ.restrict Cᶜ univ ≤ ENNReal.ofReal ε * (δ/2) := by
    rw [Measure.restrict_apply_univ]
    calc
      _ ≤ ξ ((A \ C) ∪ Aᶜ) := measure_mono (by
        intro x hx
        by_cases h : x ∈ A
        · exact Or.inl ⟨h,hx⟩
        · exact Or.inr h)
      _ ≤ _ := (measure_union_le _ _).trans (by rw [hξA,add_zero]; exact hC'.le)
  have ht := (tendsto_measure_cthickening_of_isCompact (μ := μ) hC).comp k.shrinks
  rw [hμC] at ht
  filter_upwards [ENNReal.tendsto_nhds_zero.mp ht _ hd] with j hj
  let B := {x | ε ≤ smooth (ξ.restrict Cᶜ) (k.K j) x}
  have hb : μ B ≤ δ/2 :=
    (ENNReal.mul_le_mul_iff_right he.ne' ENNReal.ofReal_ne_top).mp
      ((k.smooth_markov j ε).trans htail)
  calc
    _ ≤ μ (Metric.cthickening (k.r j) C ∪ B) := by
      apply measure_mono
      intro x hx
      by_cases hc : x ∈ Metric.cthickening (k.r j) C
      · exact Or.inl hc
      right
      change ε ≤ ‖smooth ξ (k.K j) x - 0‖ at hx
      rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg (k.smooth_nonneg j x),k.outside j hc] at hx
      exact hx
    _ ≤ _ := (measure_union_le _ _).trans ((add_le_add hj hb).trans (ENNReal.add_halves δ).le)

end Mollifier
end LSV.ProductMeasure.Smoothing
