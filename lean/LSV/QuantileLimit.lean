module

public import TauCeti.Probability.Quantile
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-!
# Lemma 6.1. Pointwise convergence of terminal quantiles

All prelimit laws may have atoms. Only the limiting law is assumed atomless
with strictly increasing cumulative distribution function.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal
namespace LSV.TerminalLaw

def normal : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩

lemma normal_null : NullSingletonClass (normal : Measure ℝ) :=
  nullSingletonClass_gaussianReal one_ne_zero

lemma normal_strict : StrictMono (cdf (normal : Measure ℝ)) := by
  intro a b hab
  apply (Measure.measure_Ioc_pos_iff_cdf_lt _).1
  apply pos_of_ne_zero
  intro h
  have hz := (gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero) h
  rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hz
  exact (not_le.mpr (sub_pos.2 hab)) hz

variable {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}

lemma cdf_tendsto [NullSingletonClass (ν : Measure ℝ)] (h : Tendsto μ atTop (𝓝 ν))
    (x : ℝ) : Tendsto (fun n ↦ cdf (μ n : Measure ℝ) x) atTop
      (𝓝 (cdf (ν : Measure ℝ) x)) := by
  have h' := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h
    (E := Iic x) (by rw [frontier_Iic, measure_singleton])
  simp only [cdf_eq_real]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h'

lemma quantile_tendsto [NullSingletonClass (ν : Measure ℝ)] (h : Tendsto μ atTop (𝓝 ν))
    (hs : StrictMono (cdf (ν : Measure ℝ))) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n ↦ (μ n : Measure ℝ).quantile u) atTop
      (𝓝 ((ν : Measure ℝ).quantile u)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    have hlt := (Measure.lt_quantile_iff (ν : Measure ℝ) hu.1 hu.2).1 ha
    filter_upwards [(cdf_tendsto h a).eventually (gt_mem_nhds hlt)] with n hn
    exact (Measure.lt_quantile_iff _ hu.1 hu.2).2 hn
  · intro b hb
    obtain ⟨a,ha,hab⟩ := exists_between hb
    have hgt := (Measure.quantile_lt_iff (ν : Measure ℝ)
      (Measure.continuous_cdf_of_noAtoms _) (hs.strictMonoOn _) hu.1 hu.2).1 ha
    filter_upwards [(cdf_tendsto h a).eventually (lt_mem_nhds hgt)] with n hn
    exact ((Measure.quantile_le_iff _ hu.1 hu.2).2 hn.le).trans_lt hab

end LSV.TerminalLaw
