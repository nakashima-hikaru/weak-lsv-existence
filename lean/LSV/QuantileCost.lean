module

public import LSV.QuantileLimit
public import LSV.EqualNorm
public import Mathlib.MeasureTheory.Measure.LevyConvergence

@[expose] public section

/-!
# Lemma 6.1. Uniform L² convergence of terminal quantiles

A law-level implication, uniform over all terminal laws with the stated
second moment and characteristic-function error. The martingale estimate
providing these hypotheses is a separate step.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal
namespace LSV.TerminalLaw

def cost (μ : ProbabilityMeasure ℝ) : ℝ :=
  ∫ t in Ioo (0:ℝ) 1, ((μ : Measure ℝ).quantile t - (normal : Measure ℝ).quantile t)^2

def unitSecond (μ : ProbabilityMeasure ℝ) : Prop :=
  (∫ x, x^2 ∂(μ : Measure ℝ)) = 1

lemma unit_normal : unitSecond normal := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
  simp only [sub_zero, NNReal.coe_one] at h
  exact h

lemma quantile_second {μ : ProbabilityMeasure ℝ} (h : unitSecond μ) :
    (∫ t in Ioo (0:ℝ) 1, ((μ : Measure ℝ).quantile t)^2) = 1 := by
  have Q := integral_map (Measure.measurable_quantile (μ : Measure ℝ)).aemeasurable
    (μ := volume.restrict (Ioo 0 1)) (f := fun x : ℝ ↦ x^2)
    (measurable_id'.pow_const 2).aestronglyMeasurable
  rw [Measure.map_quantile_volume_Ioo] at Q
  exact Q.symm.trans h

lemma quantile_memLp {μ : ProbabilityMeasure ℝ} (h : unitSecond μ) :
    MemLp (μ : Measure ℝ).quantile 2 (volume.restrict (Ioo 0 1)) := by
  apply (memLp_two_iff_integrable_sq (Measure.measurable_quantile _).aestronglyMeasurable).2
  by_contra hf
  exact one_ne_zero ((quantile_second h).symm.trans (integral_undef hf))

theorem cost_limit {μ : ℕ → ProbabilityMeasure ℝ}
    (h : Tendsto μ atTop (𝓝 normal)) (h2 : ∀ n, unitSecond (μ n)) :
    Tendsto (fun n ↦ cost (μ n)) atTop (𝓝 0) := by
  let := normal_null
  refine equal_norm_L2 (fun n ↦ quantile_memLp (h2 n)) (quantile_memLp unit_normal) ?_
    (fun n ↦ (quantile_second (h2 n)).trans (quantile_second unit_normal).symm)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact quantile_tendsto h normal_strict ht

def charBound (C : ℝ → ℝ) (e : ℝ) (μ : ProbabilityMeasure ℝ) : Prop :=
  ∀ θ : ℝ, ‖charFun (μ : Measure ℝ) θ - Complex.exp (-(θ : ℂ)^2 / 2)‖ ≤ C θ * e

lemma char_normal (θ : ℝ) :
    charFun (normal : Measure ℝ) θ = Complex.exp (-(θ : ℂ)^2 / 2) := by
  change charFun (gaussianReal 0 1) θ = _
  rw [charFun_gaussianReal]
  simp [neg_div]

theorem weak_limit {μ : ℕ → ProbabilityMeasure ℝ} {e : ℕ → ℝ} {C : ℝ → ℝ}
    (hc : ∀ n, charBound C (e n) (μ n)) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto μ atTop (𝓝 normal) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro θ
  rw [char_normal, tendsto_iff_norm_sub_tendsto_zero]
  have h := he.const_mul (C θ)
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ norm_nonneg _) (fun n ↦ hc n θ)

/-- Uniform over all laws, not just over a sequence on one probability space. -/
theorem uniform_cost (C : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ e : ℝ, 0 < e → e < δ →
      ∀ μ : ProbabilityMeasure ℝ, unitSecond μ → charBound C e μ → cost μ < ε := by
  by_contra! hn
  have hw (n : ℕ) := hn (1 / ((n:ℝ) + 1)) (by positivity)
  choose e he he' μ hm hc hb using hw
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
    (fun n ↦ (he n).le) (fun n ↦ (he' n).le)
  have h := cost_limit (weak_limit hc he0) hm
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds hε)).exists
  exact not_lt.mpr (hb n) hn

end LSV.TerminalLaw
