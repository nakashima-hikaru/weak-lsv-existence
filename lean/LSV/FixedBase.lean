module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

/-!
# §7. Passing a fixed marginal through weak convergence

The whole base measure is unchanged, so the error of a continuous L¹
approximation of an arbitrary base test is uniform over the entire sequence.
-/

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal BoundedContinuousFunction

namespace LSV.FixedBase

variable {E B : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetricSpace B] [MeasurableSpace B] [BorelSpace B]
  {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
  {Q : ProbabilityMeasure B} {p : E → B}

def test (V : ProbabilityMeasure E) (f : E →ᵇ ℝ) (p : E → B) (z : B → ℝ) : ℝ :=
  ∫ e, f e * z (p e) ∂(V : Measure E)

omit [MetricSpace B] [BorelSpace B] in
lemma test_difference (hp : Measurable p) (hq : ν.map p = Q) (f : E →ᵇ ℝ)
    {z g : B → ℝ} (hz : Integrable z Q) (hg : Integrable g Q) :
    |test ν f p z - test ν f p g| ≤ ‖f‖ * ∫ b, ‖z b - g b‖ ∂(Q : Measure B) := by
  have hP : MeasurePreserving p (ν : Measure E) (Q : Measure B) :=
    ⟨hp, congrArg Subtype.val hq⟩
  have hi : ∀ u : B → ℝ, Integrable u Q →
      Integrable (fun e ↦ f e * u (p e)) ν := by
    intro u hu
    have hu' := (hP.integrable_comp hu.aestronglyMeasurable).2 hu
    exact hu'.bdd_mul f.continuous.aestronglyMeasurable
      (Eventually.of_forall (fun e ↦ f.norm_coe_le_norm e))
  have hh : Integrable (fun b ↦ ‖z b - g b‖) Q := (hz.sub hg).norm
  have hh' := (hP.integrable_comp hh.aestronglyMeasurable).2 hh
  have hm : (∫ b, ‖z b - g b‖ ∂(Q : Measure B)) =
      ∫ e, ‖z (p e) - g (p e)‖ ∂(ν : Measure E) := by
    have h := integral_map hp.aemeasurable (hh.aestronglyMeasurable.mono_measure
      (le_of_eq hP.map_eq))
    rwa [hP.map_eq] at h
  unfold test
  rw [← integral_sub (hi z hz) (hi g hg), hm, ← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hh'.const_mul _)
  refine Eventually.of_forall fun e ↦ ?_
  change ‖f e * z (p e) - f e * g (p e)‖ ≤ ‖f‖ * ‖z (p e) - g (p e)‖
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm e) (norm_nonneg _)

theorem fixed_test_limit (hμ : Tendsto μ atTop (𝓝 ν)) (hp : Continuous p)
    (hQ : ∀ n, (μ n).map p = Q) (hν : ν.map p = Q)
    (f : E →ᵇ ℝ) {z : B → ℝ} (hz : Integrable z Q) :
    Tendsto (fun n ↦ test (μ n) f p z) atTop (𝓝 (test ν f p z)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε / (3 * (‖f‖ + 1))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨g, hg, hgI⟩ := hz.exists_boundedContinuous_integral_sub_le hd
  have herr (V : ProbabilityMeasure E) (hV : V.map p = Q) :
      |test V f p z - test V f p g| ≤ ε / 3 := by
    refine (test_difference hp.measurable hV f hz hgI).trans ?_
    refine (mul_le_mul_of_nonneg_left hg (norm_nonneg _)).trans ?_
    have hv : 3 * (‖f‖ + 1) * δ = ε := mul_div_cancel₀ ε (by positivity)
    linarith
  have ht : Tendsto (fun n ↦ test (μ n) f p g) atTop (𝓝 (test ν f p g)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ
      (f * g.compContinuous ⟨p, hp⟩)
  filter_upwards [Metric.tendsto_nhds.1 ht (ε/3) (by positivity)] with n hn
  rw [Real.dist_eq] at hn ⊢
  linarith [abs_sub_le (test (μ n) f p z) (test (μ n) f p g) (test ν f p z),
    abs_sub_le (test (μ n) f p g) (test ν f p g) (test ν f p z),
    abs_sub_comm (test ν f p g) (test ν f p z), herr (μ n) (hQ n), herr ν hν]

omit [MetricSpace B] [BorelSpace B] in
lemma unit_integrable {z : B → ℝ} (hm : Measurable z)
    (hb : ∀ b, z b ∈ Icc (0:ℝ) 1) : Integrable z Q := by
  refine (integrable_const (μ := (Q : Measure B)) (1:ℝ)).mono' hm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun b ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb b).1]
    exact (hb b).2

omit [MetricSpace B] [BorelSpace B] in
lemma unit_L1 {u : ℕ → B → ℝ} {z : B → ℝ}
    (hu : ∀ n, Measurable (u n)) (hub : ∀ n b, u n b ∈ Icc (0:ℝ) 1)
    (hz : Measurable z) (hzb : ∀ b, z b ∈ Icc (0:ℝ) 1)
    (hc : TendstoInMeasure (Q : Measure B) u atTop z) :
    Tendsto (fun n ↦ ∫ b, ‖u n b - z b‖ ∂(Q : Measure B)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have h := (tendstoInMeasure_iff_measureReal_norm.1 hc (ε/2) (half_pos hε)).eventually
    (gt_mem_nhds (half_pos hε))
  filter_upwards [h] with n hn
  let A := {b | ε/2 ≤ ‖u n b - z b‖}
  have hA : MeasurableSet A := measurableSet_le measurable_const ((hu n).sub hz).norm
  have hI : Integrable (fun b ↦ ‖u n b - z b‖) Q :=
    ((unit_integrable (hu n) (hub n)).sub (unit_integrable hz hzb)).norm
  have hJ : Integrable (A.indicator (1 : B → ℝ)) Q :=
    (integrable_const (1:ℝ)).indicator hA
  have h0 : 0 ≤ ∫ b, ‖u n b - z b‖ ∂(Q : Measure B) :=
    integral_nonneg (fun _ ↦ norm_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  calc
    _ ≤ ∫ b, ε/2 + A.indicator (1 : B → ℝ) b ∂(Q : Measure B) := by
      apply integral_mono hI ((integrable_const _).add hJ)
      intro b
      change ‖u n b - z b‖ ≤ ε/2 + A.indicator (1 : B → ℝ) b
      by_cases hb : b ∈ A
      · rw [Set.indicator_of_mem hb, Pi.one_apply, Real.norm_eq_abs]
        exact abs_le.2 ⟨by linarith [(hub n b).1, (hzb b).2],
          by linarith [(hub n b).2, (hzb b).1]⟩
      · rw [Set.indicator_of_notMem hb, add_zero]
        exact (lt_of_not_ge hb).le
    _ < ε := by
      rw [integral_add (integrable_const _) hJ, integral_indicator_one hA,
          integral_const, probReal_univ, one_smul]
      change (Q : Measure B).real A < ε/2 at hn
      linarith

theorem moving_test_limit (hμ : Tendsto μ atTop (𝓝 ν)) (hp : Continuous p)
    (hQ : ∀ n, (μ n).map p = Q) (hν : ν.map p = Q) (f : E →ᵇ ℝ)
    {u : ℕ → B → ℝ} {z : B → ℝ}
    (hu : ∀ n, Integrable (u n) Q) (hz : Integrable z Q)
    (hc : Tendsto (fun n ↦ ∫ b, ‖u n b - z b‖ ∂(Q : Measure B)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ test (μ n) f p (u n)) atTop (𝓝 (test ν f p z)) := by
  have ht := fixed_test_limit hμ hp hQ hν f hz
  have hd : Tendsto (fun n ↦ dist (test (μ n) f p (u n)) (test (μ n) f p z))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ ↦ 0)
      tendsto_const_nhds (show Tendsto
        (fun n ↦ ‖f‖ * ∫ b, ‖u n b - z b‖ ∂(Q : Measure B)) atTop (𝓝 0)
        by simpa using hc.const_mul ‖f‖) (fun n ↦ dist_nonneg)
    intro n
    simpa only [Real.dist_eq] using test_difference hp.measurable (hQ n) f (hu n) hz
  refine Metric.tendsto_nhds.2 (fun ε hε ↦ ?_)
  filter_upwards [hd.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.1 ht (ε/2) (half_pos hε)] with n hn kn
  exact (dist_triangle _ (test (μ n) f p z) _).trans_lt
    ((add_lt_add hn kn).trans_eq (add_halves ε))

end LSV.FixedBase
