module

public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.BrownianMotion.Filtered

import PaperLib.Probability.BrownianMotion.ReflectionHitting.TimeInversion
import TauCeti.Probability.BrownianMotion.RunningMaximum
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.Countable
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Running Maximum, First-Passage Times, and Exponential Stopping Laplace Transform

This module develops pathwise running maxima, level first-passage times, linearly drifted
Brownian motion, and the exponential stopping Laplace transform for filtered Brownian motion on
`[0, ∞)`:

1. **Running maximum, level first-passage time, and linearly drifted Brownian motion**:
   canonical definitions `processRunningMax`, `levelPassageTime`, and `driftedBrownian`, with
   compact-interval attainment, stopping-time and Borel measurability, and the pathwise duality
   `levelPassageTime X a ω ≤ T ↔ a ≤ processRunningMax X T ω` for continuous paths.
2. **Exponential stopping identity and drifted first-passage Laplace transform**:
   for any filtered pre-Brownian motion `W` with continuous paths starting at `0`, optional
   sampling along dyadic ceiling stopping approximations yields the general drifted Laplace
   transform `E[exp(-lam τ^μ_a) 1_{τ^μ_a < ∞}] = exp(a (μ - √(μ^2 + 2 lam)))` for all `μ ∈ ℝ`,
   `a > 0`, and `lam ≥ 0`. This immediately implies almost-sure finiteness `P(τ^μ_a < ∞) = 1` for
   `μ ≥ 0` and exact defective hitting probability `P.real(τ^μ_a < ∞) = exp(2 μ a) < 1` for
   `μ < 0`.

## Main declarations

* `ProbabilityTheory.processRunningMax`, `ProbabilityTheory.processRunningMax_def`,
  `ProbabilityTheory.processRunningMax_zero`,
  `ProbabilityTheory.exists_mem_Icc_eq_processRunningMax`,
  `ProbabilityTheory.le_processRunningMax_of_mem_Icc`, `ProbabilityTheory.processRunningMax_le_iff`.
* `ProbabilityTheory.levelPassageTime`, `ProbabilityTheory.levelPassageTime_def`,
  `ProbabilityTheory.levelPassageTime_le_iff_le_processRunningMax`,
  `ProbabilityTheory.levelPassageTime_spec_of_lt_top`.
* `ProbabilityTheory.driftedBrownian`, `ProbabilityTheory.driftedBrownian_apply`,
  `ProbabilityTheory.driftedBrownian_zero_one`, `ProbabilityTheory.continuous_driftedBrownian`,
  `ProbabilityTheory.adapted_driftedBrownian`, `ProbabilityTheory.measurable_driftedBrownian`.
* `ProbabilityTheory.isStoppingTime_levelPassageTime`,
  `ProbabilityTheory.measurable_levelPassageTime`,
  `ProbabilityTheory.measurable_processRunningMax`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.prob_levelPassageTime_driftedBrownian_lt_top`,
  `IsFilteredPreBrownianReal.integral_indicator_exp_neg_mul_levelPassageTime_driftedBrownian`,
  `IsFilteredPreBrownianReal.probReal_levelPassageTime_driftedBrownian_lt_top_of_neg`,
  `IsFilteredPreBrownianReal.probReal_levelPassageTime_driftedBrownian_lt_top_lt_one_of_neg`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Running Maximum, Level First-Passage Time, and Linearly Drifted Brownian Motion -/

namespace ProbabilityTheory

section ProcessDefinitions

variable {Ω : Type*}

/-- **Running maximum** `M^X_T(ω) = sSup ((fun t ↦ X t ω) '' Icc 0 T)` of a real process `X` up to
horizon `T : ℝ≥0`. -/
noncomputable def processRunningMax (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  sSup ((fun t ↦ X t ω) '' Icc 0 T)

/-- Definitional unfolding of `processRunningMax`. -/
theorem processRunningMax_def (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    processRunningMax X T ω = sSup ((fun t ↦ X t ω) '' Icc 0 T) := rfl

/-- At horizon `T = 0`, `processRunningMax X 0 ω` equals `X 0 ω`. -/
@[simp, grind =]
theorem processRunningMax_zero (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    processRunningMax X 0 ω = X 0 ω := by
  simp [processRunningMax_def]

/-- On a continuous path, `processRunningMax X T ω` is attained at some time `t ∈ Icc 0 T`. -/
theorem exists_mem_Icc_eq_processRunningMax {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (T : ℝ≥0) :
    ∃ t ∈ Icc 0 T, X t ω = processRunningMax X T ω := by
  have hK : IsCompact ((fun t ↦ X t ω) '' Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn hcont.continuousOn
  have hne : ((fun t ↦ X t ω) '' Icc 0 T).Nonempty :=
    (nonempty_Icc.mpr (bot_le : (0 : ℝ≥0) ≤ T)).image _
  exact hK.sSup_mem hne

/-- Pointwise bound `X t ω ≤ processRunningMax X T ω` for `t ∈ Icc 0 T` on a continuous path. -/
theorem le_processRunningMax_of_mem_Icc {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) {t T : ℝ≥0} (ht : t ∈ Icc 0 T) :
    X t ω ≤ processRunningMax X T ω :=
  le_csSup (isCompact_Icc.image_of_continuousOn hcont.continuousOn).bddAbove ⟨t, ht, rfl⟩

/-- Upper-bound characterization `processRunningMax X T ω ≤ a ↔ ∀ t ∈ Icc 0 T, X t ω ≤ a` on a
continuous path. -/
theorem processRunningMax_le_iff {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (T : ℝ≥0) (a : ℝ) :
    processRunningMax X T ω ≤ a ↔ ∀ t ∈ Icc 0 T, X t ω ≤ a := by
  refine ⟨fun h t ht ↦ (le_processRunningMax_of_mem_Icc hcont ht).trans h, fun h ↦ ?_⟩
  obtain ⟨t, ht, heq⟩ := exists_mem_Icc_eq_processRunningMax hcont T
  exact heq ▸ h t ht

/-- **First-passage time** `τ^X_a(ω) = hittingAfter X (Ici a) 0 ω ∈ WithTop ℝ≥0` of a real process
`X` into `[a, ∞)`. -/
noncomputable def levelPassageTime (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  hittingAfter X (Ici a) 0 ω

/-- Definitional unfolding of `levelPassageTime`. -/
theorem levelPassageTime_def (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) :
    levelPassageTime X a ω = hittingAfter X (Ici a) 0 ω := rfl

/-- **Pathwise duality between first-passage time and running maximum**: on a continuous path,
`levelPassageTime X a ω ≤ T ↔ a ≤ processRunningMax X T ω`. -/
theorem levelPassageTime_le_iff_le_processRunningMax {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (T : ℝ≥0) (a : ℝ) :
    levelPassageTime X a ω ≤ T ↔ a ≤ processRunningMax X T ω := by
  rw [levelPassageTime_def, isClosed_Ici.hittingAfter_le_iff hcont]
  obtain ⟨t₀, ht₀, heq⟩ := exists_mem_Icc_eq_processRunningMax hcont T
  constructor
  · rintro ⟨u, hu, hau⟩
    exact hau.trans (le_processRunningMax_of_mem_Icc hcont hu)
  · intro ha
    exact ⟨t₀, ht₀, heq.symm ▸ ha⟩

/-- On a continuous path starting at `X 0 ω ≤ a`, whenever `levelPassageTime X a ω < ⊤`, the path
hits `a` exactly at `τ` (`X τ ω = a`) and stays `≤ a` for all `t ≤ τ`. -/
theorem levelPassageTime_spec_of_lt_top {X : ℝ≥0 → Ω → ℝ} {ω : Ω} {a : ℝ}
    (hcont : Continuous (X · ω)) (h0 : X 0 ω ≤ a)
    (hfin : levelPassageTime X a ω < ⊤) :
    X ((levelPassageTime X a ω).untopD 0) ω = a ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ levelPassageTime X a ω → X t ω ≤ a := by
  obtain ⟨u, hu_eq, _, hu_mem⟩ := isClosed_Ici.exists_hittingAfter_eq hcont hfin.ne
  have huntop : (levelPassageTime X a ω).untopD 0 = u := by
    rw [levelPassageTime_def, hu_eq]
    rfl
  have hle_before : ∀ t : ℝ≥0, t < u → X t ω < a := fun t htu ↦ by
    by_contra hge
    have hhit : hittingAfter X (Ici a) 0 ω ≤ t :=
      hittingAfter_le_of_mem (bot_le : (0 : ℝ≥0) ≤ t) (not_lt.mp hge)
    exact (WithTop.coe_lt_coe.mpr htu).not_ge (hu_eq ▸ hhit)
  have heq_a : X u ω = a := by
    rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ u) with rfl | hu_pos
    · exact le_antisymm h0 hu_mem
    · refine le_antisymm ?_ hu_mem
      have hlim : Tendsto (fun t ↦ X t ω) (𝓝[<] u) (𝓝 (X u ω)) :=
        hcont.continuousAt.continuousWithinAt.tendsto
      have hne : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu_pos⟩
      exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ (hle_before t ht).le)
  refine ⟨huntop ▸ heq_a, fun t ht ↦ ?_⟩
  rw [levelPassageTime_def, hu_eq, WithTop.coe_le_coe] at ht
  rcases eq_or_lt_of_le ht with rfl | htu
  · exact heq_a.le
  · exact (hle_before t htu).le

/-- **Linearly drifted Brownian motion** `W^{μ, σ}_t(ω) = μ * t + σ * W_t(ω)`. -/
def driftedBrownian (μ σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  μ * (t : ℝ) + σ * W t ω

/-- Pointwise evaluation `driftedBrownian μ σ W t ω = μ * (t : ℝ) + σ * W t ω`. -/
@[simp, grind =]
theorem driftedBrownian_apply (μ σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    driftedBrownian μ σ W t ω = μ * (t : ℝ) + σ * W t ω := rfl

/-- At zero drift `μ = 0` and unit volatility `σ = 1`, `driftedBrownian 0 1 W` equals `W`. -/
@[simp, grind =]
theorem driftedBrownian_zero_one (W : ℝ≥0 → Ω → ℝ) :
    driftedBrownian 0 1 W = W := by
  ext t ω
  simp

/-- Sample-path continuity of `driftedBrownian μ σ W` from path continuity of `W`. -/
theorem continuous_driftedBrownian (μ σ : ℝ) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) :
    Continuous (fun t ↦ driftedBrownian μ σ W t ω) :=
  (continuous_const.mul NNReal.continuous_coe).add (continuous_const.mul hcont)

end ProcessDefinitions

section ProcessMeasurability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {X W : ℝ≥0 → Ω → ℝ}

/-- `driftedBrownian μ σ W` is adapted to `ℱ` whenever `W` is adapted to `ℱ`. -/
theorem adapted_driftedBrownian (μ σ : ℝ) (hW : Adapted ℱ W) :
    Adapted ℱ (driftedBrownian μ σ W) := fun t ↦
  ((hW t).const_mul σ).const_add (μ * (t : ℝ))

/-- Borel measurability of `driftedBrownian μ σ W t` from measurability of `W t`. -/
@[fun_prop]
theorem measurable_driftedBrownian (μ σ : ℝ) (hW : ∀ t, Measurable (W t)) (t : ℝ≥0) :
    Measurable (driftedBrownian μ σ W t) :=
  ((hW t).const_mul σ).const_add (μ * (t : ℝ))

/-- `levelPassageTime X a` is an `ℱ`-stopping time whenever `X` is `ℱ`-adapted and has everywhere
continuous sample paths. -/
theorem isStoppingTime_levelPassageTime (hX : Adapted ℱ X) (hcont : ∀ ω, Continuous (X · ω))
    (a : ℝ) :
    IsStoppingTime ℱ (levelPassageTime X a) :=
  hX.isStoppingTime_hittingAfter_of_isClosed hcont isClosed_Ici 0

/-- `levelPassageTime X a` is Borel measurable whenever each `X t` is measurable and paths are
everywhere continuous. -/
@[fun_prop]
theorem measurable_levelPassageTime (hmeas : ∀ t, Measurable (X t))
    (hcont : ∀ ω, Continuous (X · ω)) (a : ℝ) :
    Measurable (levelPassageTime X a) :=
  TauCeti.Probability.measurable_hittingAfter_Ici hmeas hcont a

/-- `processRunningMax X T` is Borel measurable whenever each `X t` is measurable and paths are
everywhere continuous. -/
@[fun_prop]
theorem measurable_processRunningMax (hmeas : ∀ t, Measurable (X t))
    (hcont : ∀ ω, Continuous (X · ω)) (T : ℝ≥0) :
    Measurable (processRunningMax X T) := by
  refine measurable_of_Iio fun a ↦ ?_
  have heq : processRunningMax X T ⁻¹' Iio a =
      {ω | (T : WithTop ℝ≥0) < levelPassageTime X a ω} := by
    ext ω
    rw [mem_preimage, mem_Iio, mem_ofPred_eq, ← not_le, ← not_le,
      levelPassageTime_le_iff_le_processRunningMax (hcont ω) T a]
  rw [heq]
  exact measurableSet_lt measurable_const (measurable_levelPassageTime hmeas hcont a)

end ProcessMeasurability

end ProbabilityTheory

/-! ### 2. Exponential Stopping Identity and Drifted First-Passage Laplace Transform -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section FirstPassageLaplace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma stoppedValue_exponentialMartingale_min_const
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (θ : ℝ) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (T : ℝ≥0) :
    AEStronglyMeasurable
      (stoppedValue (exponentialMartingale θ W) (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0))) P ∧
    ∫ ω, stoppedValue (exponentialMartingale θ W)
      (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0)) ω ∂P = 1 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let σn : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (TauCeti.dyadicCeilTime n (τ ω)) (T : WithTop ℝ≥0)
  have hσn_st : ∀ n, IsStoppingTime ℱ (σn n) := fun n ↦
    (hτ.dyadicCeilTime n).min (isStoppingTime_const ℱ T)
  have hσn_cnt : ∀ n, (range (σn n)).Countable := fun n ↦
    (TauCeti.countable_range_dyadicCeilTime τ n).range_min
      ((countable_singleton _).mono range_const_subset)
  have hσn_le : ∀ n ω, σn n ω ≤ T := fun n ω ↦ min_le_right _ _
  have hM := hW.martingale_exponentialMartingale θ
  have hint_n : ∀ n, Integrable (stoppedValue (exponentialMartingale θ W) (σn n)) P := fun n ↦
    hM.integrable_stoppedValue_of_countable_range (hσn_st n) (hσn_cnt n) (hσn_le n)
  have hexp_n : ∀ n, ∫ ω, stoppedValue (exponentialMartingale θ W) (σn n) ω ∂P = 1 := fun n ↦ by
    have hce := hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      (hσn_st n) (hσn_le n) (hσn_cnt n)
    rw [integral_congr_ae hce, integral_condExp, hW.integral_exponentialMartingale θ T]
  let bound : Ω → ℝ := fun ω ↦ (⨆ t ≤ T, ENNReal.ofReal (exponentialMartingale θ W t ω)).toReal
  have hrc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ W u ω) (Ioi t) t :=
    Eventually.of_forall fun ω t _ ↦ (hcont ω).continuousAt.continuousWithinAt
  have hlt_top := hW.lintegral_iSup_exponentialMartingale_lt_top hrc θ
  have hmeas_sup :
      AEMeasurable (fun ω ↦ ⨆ t ≤ T, ENNReal.ofReal (exponentialMartingale θ W t ω)) P :=
    aemeasurable_iSup_le_ofReal (fun t ↦ (hW.integrable_exponentialMartingale θ t).aemeasurable)
      (Eventually.of_forall fun ω t _ ↦ by
        simp_rw [exponentialMartingale_def]
        exact ((((hcont ω).continuousAt.continuousWithinAt).const_mul θ).sub
          (((NNReal.continuous_coe.const_mul (θ ^ 2)).div_const 2).continuousWithinAt)).rexp)
  have hae_ne_top : ∀ᵐ ω ∂P, (⨆ t ≤ T, ENNReal.ofReal (exponentialMartingale θ W t ω)) ≠ ∞ :=
    (ae_lt_top' hmeas_sup hlt_top.ne).mono fun _ h ↦ h.ne
  have hint_bound : Integrable bound P :=
    integrable_toReal_of_lintegral_ne_top hmeas_sup hlt_top.ne
  have hdom : ∀ n, ∀ᵐ ω ∂P, ‖stoppedValue (exponentialMartingale θ W) (σn n) ω‖ ≤ bound ω := by
    intro n
    filter_upwards [hae_ne_top] with ω hfin
    rw [stoppedValue, Real.norm_eq_abs, abs_of_pos (exponentialMartingale_pos θ W _ ω)]
    have hle_T : (σn n ω).untopA ≤ T := by
      cases hval : σn n ω with
      | top => exact False.elim (WithTop.not_top_le_coe T (hval ▸ hσn_le n ω))
      | coe u => simpa using WithTop.coe_le_coe.mp (hval ▸ hσn_le n ω)
    have hle_sup : ENNReal.ofReal (exponentialMartingale θ W (σn n ω).untopA ω) ≤
        ⨆ t ≤ T, ENNReal.ofReal (exponentialMartingale θ W t ω) :=
      le_iSup₂ (f := fun t _ ↦ ENNReal.ofReal (exponentialMartingale θ W t ω))
        (σn n ω).untopA hle_T
    have hmono := ENNReal.toReal_mono hfin hle_sup
    rwa [ENNReal.toReal_ofReal (exponentialMartingale_pos θ W _ ω).le] at hmono
  have hlim_pt : ∀ ω, Tendsto (fun n ↦ stoppedValue (exponentialMartingale θ W) (σn n) ω)
      atTop (𝓝 (stoppedValue (exponentialMartingale θ W)
        (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0)) ω)) := by
    intro ω
    have hZ_cont : Continuous (fun u ↦ exponentialMartingale θ W u ω) := by
      simp_rw [exponentialMartingale_def]
      have h1 : Continuous (fun u : ℝ≥0 ↦ θ * W u ω - θ ^ 2 * (u : ℝ) / 2) :=
        (continuous_const.mul (hcont ω)).sub
          ((continuous_const.mul NNReal.continuous_coe).div_const 2)
      exact continuous_exp.comp h1
    have hconv := TauCeti.tendsto_stoppedProcess_dyadicCeilTime (exponentialMartingale θ W) τ T ω
      hZ_cont.continuousAt.continuousWithinAt
    simpa only [stoppedProcess_eq_stoppedValue_apply, min_comm (T : WithTop ℝ≥0), σn] using hconv
  have haesm : AEStronglyMeasurable
      (stoppedValue (exponentialMartingale θ W) (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0))) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hint_n n).aestronglyMeasurable)
      (Eventually.of_forall hlim_pt)
  have hlim_int := tendsto_integral_of_dominated_convergence bound
    (fun n ↦ (hint_n n).aestronglyMeasurable) hint_bound hdom (Eventually.of_forall hlim_pt)
  simp_rw [hexp_n] at hlim_int
  exact ⟨haesm, tendsto_nhds_unique hlim_int tendsto_const_nhds⟩

private lemma measurable_levelPassageTime_drifted (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (μ a : ℝ) :
    Measurable (levelPassageTime (driftedBrownian μ 1 W) a) :=
  measurable_levelPassageTime (fun t ↦ measurable_driftedBrownian μ 1
    (fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl) t)
    (fun ω ↦ continuous_driftedBrownian μ 1 (hcont ω)) a

private lemma tendsto_exp_stopped_atTop (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    (μ : ℝ) {a : ℝ} (ha : 0 < a) {lam : ℝ} (hlam : 0 ≤ lam)
    {θ : ℝ} (hθ_pos : 0 < θ) (hθ_def : θ = √(μ ^ 2 + 2 * lam) - μ)
    (hZ_X : ∀ t ω, exponentialMartingale θ W t ω = exp (θ * driftedBrownian μ 1 W t ω - lam * t))
    (hX_le_a : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ levelPassageTime (driftedBrownian μ 1 W) a ω →
      driftedBrownian μ 1 W t ω ≤ a)
    {ω : Ω} (hω_slln : Tendsto (fun t : ℝ≥0 ↦ W t ω / (t : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ stoppedValue (exponentialMartingale θ W)
      (fun ω' ↦ min (levelPassageTime (driftedBrownian μ 1 W) a ω') ((N : ℝ≥0) : WithTop ℝ≥0)) ω)
      atTop (𝓝 ({ω' | levelPassageTime (driftedBrownian μ 1 W) a ω' < ⊤}.indicator
        (fun ω' ↦ exp (θ * a - lam *
          (((levelPassageTime (driftedBrownian μ 1 W) a ω').untopD 0 : ℝ≥0) : ℝ))) ω)) := by
  let X := driftedBrownian μ 1 W
  let τ := levelPassageTime X a
  have hX_cont : Continuous (X · ω) := continuous_driftedBrownian μ 1 (hcont ω)
  have hX0 : X 0 ω = 0 := by simp [X, h0 ω]
  have hfn_eq : ∀ N : ℕ, stoppedValue (exponentialMartingale θ W)
      (fun ω' ↦ min (τ ω') ((N : ℝ≥0) : WithTop ℝ≥0)) ω =
      exp (θ * X (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA ω -
        lam * (((min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ≥0) : ℝ)) := fun N ↦ by
    rw [← hZ_X]; rfl
  cases hτ_val : τ ω with
  | coe u =>
    have hfin : τ ω < ⊤ := hτ_val ▸ WithTop.coe_lt_top u
    have hmem : ω ∈ {ω' | τ ω' < ⊤} := hfin
    have hspec := (levelPassageTime_spec_of_lt_top hX_cont (hX0.trans_le ha.le) hfin).1
    have huntop : (τ ω).untopD 0 = u := by rw [hτ_val]; rfl
    change X ((τ ω).untopD 0) ω = a at hspec
    rw [huntop] at hspec
    rw [indicator_of_mem hmem, huntop]
    refine tendsto_atTop_of_eventually_const (i₀ := ⌈(u : ℝ)⌉₊) fun N hN ↦ ?_
    have huN : u ≤ (N : ℝ≥0) := NNReal.coe_le_coe.mp ((Nat.le_ceil _).trans (by exact_mod_cast hN))
    have huntopA : (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA = u := by
      rw [hτ_val, min_eq_left (WithTop.coe_le_coe.mpr huN)]; rfl
    rw [hfn_eq N, huntopA, hspec]
  | top =>
    have hnmem : ω ∉ {ω' | τ ω' < ⊤} := fun hlt ↦ hlt.ne hτ_val
    rw [indicator_of_notMem hnmem]
    have hfn_top : (fun N : ℕ ↦ stoppedValue (exponentialMartingale θ W)
          (fun ω' ↦ min (levelPassageTime (driftedBrownian μ 1 W) a ω')
            ((N : ℝ≥0) : WithTop ℝ≥0)) ω) =
        fun N : ℕ ↦ exp (θ * X (N : ℝ≥0) ω - lam * (N : ℝ)) := funext fun N ↦ by
      have huntopA : (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA = (N : ℝ≥0) := by
        rw [hτ_val, min_eq_right le_top]; rfl
      exact (hfn_eq N).trans (by rw [huntopA, NNReal.coe_natCast])
    rw [hfn_top]
    refine tendsto_exp_atBot.comp ?_
    rcases hlam.eq_or_lt with rfl | hlam_pos
    · have hμ_neg : μ < 0 := by
        by_contra hμ_nonneg
        push Not at hμ_nonneg
        exact hθ_pos.ne' (by rw [hθ_def, mul_zero, add_zero, sqrt_sq hμ_nonneg, sub_self])
      have hWN := hω_slln.comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))
      have hslope : Tendsto (fun N : ℕ ↦ θ * (μ + W (N : ℝ≥0) ω / (N : ℝ))) atTop (𝓝 (θ * μ)) := by
        have hadd := tendsto_const_nhds (x := μ).add hWN
        rw [add_zero] at hadd
        exact hadd.const_mul θ
      refine (tendsto_natCast_atTop_atTop.atTop_mul_neg
        (mul_neg_of_pos_of_neg hθ_pos hμ_neg) hslope).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      change (N : ℝ) * (θ * (μ + W (N : ℝ≥0) ω / (N : ℝ))) =
        θ * driftedBrownian μ 1 W (N : ℝ≥0) ω - 0 * (N : ℝ)
      rw [driftedBrownian_apply]; push_cast; field_simp [hN_ne]; ring
    · refine tendsto_atBot_mono (f := fun N : ℕ ↦ θ * a - lam * (N : ℝ))
        (fun N ↦ by
          have hle : ((N : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω := hτ_val ▸ le_top
          have := hX_le_a ω (N : ℝ≥0) hle
          nlinarith) ?_
      exact tendsto_const_nhds.add_atBot
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hlam_pos))

private lemma laplace_stopped_of_theta_pos (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    (μ : ℝ) {a : ℝ} (ha : 0 < a) {lam : ℝ} (hlam : 0 ≤ lam)
    (hθ_pos : 0 < √(μ ^ 2 + 2 * lam) - μ) :
    ∫ ω, {ω' | levelPassageTime (driftedBrownian μ 1 W) a ω' < ⊤}.indicator
      (fun ω' ↦ exp (-lam * (((levelPassageTime (driftedBrownian μ 1 W) a ω').untopD 0 : ℝ≥0) : ℝ)))
        ω ∂P =
      exp (a * (μ - √(μ ^ 2 + 2 * lam))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X := driftedBrownian μ 1 W
  let τ := levelPassageTime X a
  let θ := √(μ ^ 2 + 2 * lam) - μ
  have hX_cont : ∀ ω, Continuous (X · ω) := fun ω ↦ continuous_driftedBrownian μ 1 (hcont ω)
  have hX0 : ∀ ω, X 0 ω = 0 := fun ω ↦ by simp [X, h0 ω]
  have hτ_st : IsStoppingTime ℱ τ :=
    isStoppingTime_levelPassageTime (adapted_driftedBrownian μ 1 hW.adapted) hX_cont a
  have hθ_eq : θ ^ 2 / 2 + μ * θ = lam := by
    have hrad : 0 ≤ μ ^ 2 + 2 * lam := by positivity
    dsimp [θ]
    calc (√(μ ^ 2 + 2 * lam) - μ) ^ 2 / 2 + μ * (√(μ ^ 2 + 2 * lam) - μ)
        = (√(μ ^ 2 + 2 * lam) ^ 2 - 2 * μ * √(μ ^ 2 + 2 * lam) + μ ^ 2) / 2 +
            μ * √(μ ^ 2 + 2 * lam) - μ ^ 2 := by ring
      _ = (μ ^ 2 + 2 * lam - 2 * μ * √(μ ^ 2 + 2 * lam) + μ ^ 2) / 2 +
            μ * √(μ ^ 2 + 2 * lam) - μ ^ 2 := by rw [sq_sqrt hrad]
      _ = lam := by ring
  have hZ_X : ∀ (t : ℝ≥0) (ω : Ω),
      exponentialMartingale θ W t ω = exp (θ * X t ω - lam * (t : ℝ)) := fun t ω ↦ by
    rw [exponentialMartingale_def]; congr 1; dsimp [X]; linear_combination -(t : ℝ) * hθ_eq
  let fn : ℕ → Ω → ℝ := fun N ω ↦
    stoppedValue (exponentialMartingale θ W) (fun ω' ↦ min (τ ω') ((N : ℝ≥0) : WithTop ℝ≥0)) ω
  have hfn_step := fun N : ℕ ↦
    stoppedValue_exponentialMartingale_min_const hW hcont θ hτ_st (N : ℝ≥0)
  have hX_le_a : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ ω → X t ω ≤ a := fun ω t ht ↦ by
    cases hτ_val : τ ω with
    | top =>
      by_contra hgt
      have hhit : τ ω ≤ t :=
        hittingAfter_le_of_mem (bot_le : (0 : ℝ≥0) ≤ t) (mem_Ici.mpr (not_le.mp hgt).le)
      exact WithTop.not_top_le_coe t (hτ_val ▸ hhit)
    | coe u =>
      have hfin : τ ω < ⊤ := hτ_val ▸ WithTop.coe_lt_top u
      exact (levelPassageTime_spec_of_lt_top (hX_cont ω) ((hX0 ω).trans_le ha.le) hfin).2 t ht
  have hfn_dom : ∀ N : ℕ, ∀ᵐ ω ∂P, ‖fn N ω‖ ≤ exp (θ * a) := fun N ↦ Eventually.of_forall fun ω ↦ by
    have hfn_eq : fn N ω = exp (θ * X (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA ω -
        lam * (((min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ≥0) : ℝ)) := by rw [← hZ_X]; rfl
    rw [hfn_eq, Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
    let u : ℝ≥0 := (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA
    have hu_le : (u : WithTop ℝ≥0) ≤ τ ω := by
      cases hval : min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0) with
      | top => exact False.elim (WithTop.not_top_le_coe (N : ℝ≥0) (hval ▸ min_le_right _ _))
      | coe v =>
        have hv : u = v := by
          rw [show u = (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA from rfl, hval]; rfl
        exact hv ▸ hval ▸ min_le_left _ _
    have hXa : X u ω ≤ a := hX_le_a ω u hu_le
    have hlam_u : 0 ≤ lam * (u : ℝ) := mul_nonneg hlam u.coe_nonneg
    nlinarith
  let g : Ω → ℝ := fun ω ↦ {ω' | τ ω' < ⊤}.indicator
    (fun ω' ↦ exp (θ * a - lam * (((τ ω').untopD 0 : ℝ≥0) : ℝ))) ω
  have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun N ↦ fn N ω) atTop (𝓝 (g ω)) :=
    (hW.ae_tendsto_div_atTop_zero (Eventually.of_forall hcont)).mono fun ω hω ↦
      tendsto_exp_stopped_atTop hcont h0 μ ha hlam hθ_pos rfl hZ_X hX_le_a hω
  have hint_lim := tendsto_integral_of_dominated_convergence (fun _ ↦ exp (θ * a))
    (fun N ↦ (hfn_step N).1) (integrable_const _) hfn_dom hlim_ae
  rw [show (fun N : ℕ ↦ ∫ ω, fn N ω ∂P) = fun _ ↦ (1 : ℝ) from funext fun N ↦ (hfn_step N).2]
    at hint_lim
  have hint_g : ∫ ω, g ω ∂P = 1 := tendsto_nhds_unique hint_lim tendsto_const_nhds
  have hg_factor : ∀ ω, g ω = exp (θ * a) * {ω' | τ ω' < ⊤}.indicator
      (fun ω' ↦ exp (-lam * (((τ ω').untopD 0 : ℝ≥0) : ℝ))) ω := fun ω ↦ by
    dsimp [g]
    by_cases hω : ω ∈ {ω' | τ ω' < ⊤}
    · rw [indicator_of_mem hω, indicator_of_mem hω, ← exp_add]; ring_nf
    · rw [indicator_of_notMem hω, indicator_of_notMem hω, mul_zero]
  simp_rw [hg_factor] at hint_g
  rw [integral_const_mul] at hint_g
  rw [show ∫ ω, {ω' | τ ω' < ⊤}.indicator
      (fun ω' ↦ exp (-lam * (((τ ω').untopD 0 : ℝ≥0) : ℝ))) ω ∂P = exp (-(θ * a)) by
    rw [exp_neg]; exact eq_inv_of_mul_eq_one_right hint_g]
  congr 1; dsimp [θ]; ring

/-- **Almost-sure finiteness of level passage time under nonnegative drift**: if `0 ≤ μ` and
`0 < a`, then `P {ω | levelPassageTime (driftedBrownian μ 1 W) a ω < ⊤} = 1`. -/
theorem prob_levelPassageTime_driftedBrownian_lt_top (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {μ : ℝ} (hμ : 0 ≤ μ) {a : ℝ} (ha : 0 < a) :
    P {ω | levelPassageTime (driftedBrownian μ 1 W) a ω < ⊤} = 1 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := levelPassageTime (driftedBrownian μ 1 W) a
  have hτ_meas : Measurable τ := measurable_levelPassageTime_drifted hW hcont μ a
  have hmeas_set : MeasurableSet {ω | τ ω < ⊤} := measurableSet_lt hτ_meas measurable_const
  have hmeas_untop : Measurable (fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (hτ_meas.untopD 0)
  let seq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hseq_pos : ∀ n, 0 < seq n := fun n ↦ by dsimp [seq]; positivity
  have hseq_lim : Tendsto seq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let g : ℕ → Ω → ℝ := fun n ω ↦
    {ω' | τ ω' < ⊤}.indicator (fun ω' ↦ exp (-seq n * (((τ ω').untopD 0 : ℝ≥0) : ℝ))) ω
  let g0 : Ω → ℝ := {ω' | τ ω' < ⊤}.indicator (fun _ ↦ (1 : ℝ))
  have hg_meas : ∀ n, AEStronglyMeasurable (g n) P := fun n ↦
    (((continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp hmeas_untop)
      |>.indicator hmeas_set).aestronglyMeasurable
  have hg_dom : ∀ n, ∀ᵐ ω ∂P, ‖g n ω‖ ≤ 1 := fun n ↦ Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]
    dsimp [g]
    by_cases hω : ω ∈ {ω' | τ ω' < ⊤}
    · rw [indicator_of_mem hω, abs_of_pos (exp_pos _), exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hseq_pos n).le) (NNReal.coe_nonneg _)
    · rw [indicator_of_notMem hω, abs_zero]
      exact zero_le_one
  have hg_lim : ∀ ω, Tendsto (fun n ↦ g n ω) atTop (𝓝 (g0 ω)) := fun ω ↦ by
    dsimp [g, g0]
    by_cases hω : ω ∈ {ω' | τ ω' < ⊤}
    · rw [indicator_of_mem hω]
      simp_rw [indicator_of_mem hω]
      have h1 : Tendsto (fun n ↦ -seq n * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
        simpa using (hseq_lim.neg).mul_const (((τ ω).untopD 0 : ℝ≥0) : ℝ)
      have hexp1 : Tendsto (fun n ↦ exp (-seq n * (((τ ω).untopD 0 : ℝ≥0) : ℝ))) atTop
          (𝓝 (exp 0)) :=
        ((continuous_exp.tendsto 0).comp h1).congr fun _ ↦ rfl
      rwa [exp_zero] at hexp1
    · rw [indicator_of_notMem hω]
      simp_rw [indicator_of_notMem hω]
      exact tendsto_const_nhds
  have hint_lim := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    hg_meas (integrable_const 1) hg_dom (Eventually.of_forall hg_lim)
  have hg_eq : ∀ n, ∫ ω, g n ω ∂P = exp (a * (μ - √(μ ^ 2 + 2 * seq n))) := fun n ↦ by
    refine laplace_stopped_of_theta_pos hW hcont h0 μ ha (hseq_pos n).le ?_
    have hlt : μ ^ 2 < μ ^ 2 + 2 * seq n := lt_add_of_pos_right _ (by positivity)
    exact sub_pos.mpr ((sqrt_sq hμ).symm.trans_lt (sqrt_lt_sqrt (sq_nonneg μ) hlt))
  simp_rw [hg_eq] at hint_lim
  have hrhs_lim : Tendsto (fun n ↦ exp (a * (μ - √(μ ^ 2 + 2 * seq n)))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ a * (μ - √(μ ^ 2 + 2 * seq n))) atTop
        (𝓝 (a * (μ - √(μ ^ 2 + 2 * 0)))) :=
      (((tendsto_const_nhds.add (hseq_lim.const_mul 2)).sqrt).const_sub μ).const_mul a
    rw [mul_zero, add_zero, sqrt_sq hμ, sub_self, mul_zero] at h1
    simpa only [Function.comp_def, exp_zero] using (continuous_exp.tendsto 0).comp h1
  have hint_g0 : ∫ ω, g0 ω ∂P = 1 := tendsto_nhds_unique hint_lim hrhs_lim
  rw [integral_indicator_const (1 : ℝ) hmeas_set, smul_eq_mul, mul_one] at hint_g0
  exact (ENNReal.toReal_eq_one_iff _).mp hint_g0

/-- **General drifted exponential stopping Laplace transform**: for any real drift `μ : ℝ`,
threshold `0 < a`, and rate `0 ≤ lam`,
`E[exp(-lam τ^μ_a) 1_{τ^μ_a < ∞}] = exp(a * (μ - √(μ^2 + 2 * lam)))`. -/
theorem integral_indicator_exp_neg_mul_levelPassageTime_driftedBrownian
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) (μ : ℝ) {a : ℝ} (ha : 0 < a) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, {ω' | levelPassageTime (driftedBrownian μ 1 W) a ω' < ⊤}.indicator
      (fun ω' ↦ exp (-lam * (((levelPassageTime (driftedBrownian μ 1 W) a ω').untopD 0 : ℝ≥0) : ℝ)))
        ω ∂P =
      exp (a * (μ - √(μ ^ 2 + 2 * lam))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · rcases lt_or_ge μ 0 with hμ_neg | hμ_nonneg
    · refine laplace_stopped_of_theta_pos hW hcont h0 μ ha le_rfl ?_
      rw [mul_zero, add_zero, sqrt_sq_eq_abs, abs_of_neg hμ_neg]
      linarith
    · have hp1 := prob_levelPassageTime_driftedBrownian_lt_top hW hcont h0 hμ_nonneg ha
      have hmeas_set : MeasurableSet {ω | levelPassageTime (driftedBrownian μ 1 W) a ω < ⊤} :=
        measurableSet_lt (measurable_levelPassageTime_drifted hW hcont μ a) measurable_const
      simp only [neg_zero, zero_mul, exp_zero, mul_zero, add_zero, sqrt_sq hμ_nonneg, sub_self]
      rw [integral_indicator_const (1 : ℝ) hmeas_set, smul_eq_mul, mul_one, Measure.real, hp1,
        ENNReal.toReal_one]
  · refine laplace_stopped_of_theta_pos hW hcont h0 μ ha hlam_pos.le ?_
    have hlt : μ ^ 2 < μ ^ 2 + 2 * lam := lt_add_of_pos_right _ (by positivity)
    have habs : |μ| < √(μ ^ 2 + 2 * lam) :=
      (sqrt_sq_eq_abs μ).symm.trans_lt (sqrt_lt_sqrt (sq_nonneg μ) hlt)
    exact sub_pos.mpr ((le_abs_self μ).trans_lt habs)

/-- **Exact defective ever-hitting probability under negative drift**: for `μ < 0` and `0 < a`,
`P.real {ω | levelPassageTime (driftedBrownian μ 1 W) a ω < ⊤} = exp (2 * μ * a)`. -/
theorem probReal_levelPassageTime_driftedBrownian_lt_top_of_neg
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {μ : ℝ} (hμ : μ < 0) {a : ℝ} (ha : 0 < a) :
    P.real {ω | levelPassageTime (driftedBrownian μ 1 W) a ω < ⊤} = exp (2 * μ * a) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hlap := hW.integral_indicator_exp_neg_mul_levelPassageTime_driftedBrownian
    hcont h0 μ ha (lam := 0) le_rfl
  have hmeas_set : MeasurableSet {ω | levelPassageTime (driftedBrownian μ 1 W) a ω < ⊤} :=
    measurableSet_lt (measurable_levelPassageTime_drifted hW hcont μ a) measurable_const
  simp only [neg_zero, zero_mul, exp_zero, mul_zero, add_zero, sqrt_sq_eq_abs,
    abs_of_neg hμ] at hlap
  rw [integral_indicator_const (1 : ℝ) hmeas_set, smul_eq_mul, mul_one] at hlap
  rw [hlap]
  congr 1
  ring

/-- Strict defectiveness `< 1` of the ever-hitting probability under negative drift `μ < 0` and
positive threshold `0 < a`. -/
theorem probReal_levelPassageTime_driftedBrownian_lt_top_lt_one_of_neg
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {μ : ℝ} (hμ : μ < 0) {a : ℝ} (ha : 0 < a) :
    P.real {ω | levelPassageTime (driftedBrownian μ 1 W) a ω < ⊤} < 1 := by
  rw [hW.probReal_levelPassageTime_driftedBrownian_lt_top_of_neg hcont h0 hμ ha, exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hμ) ha

end FirstPassageLaplace

end TauCeti.Probability.IsFilteredPreBrownianReal
