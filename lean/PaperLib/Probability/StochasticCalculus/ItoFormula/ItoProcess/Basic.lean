module

public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Probability.BrownianMotion.StrongMarkov
import PaperLib.Probability.StochasticCalculus.ItoFormula.Brownian
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Probability.Process.StochasticInterval

/-!
# One-Dimensional Brownian Itô Processes: Definition, Basic API, and Elementary Itô Lemmas

This module defines canonical one-dimensional continuous Brownian Itô processes
(`ProbabilityTheory.IsItoProcess`), establishes their basic structural constructors (`const`,
`of_brownian`, `add`, `stoppedProcess`), and proves the finite-interval and simple-diffusion
Itô-formula building blocks used to assemble the general `C²` Itô formula on open domains `U ⊆ ℝ`.

## Main declarations

* `ProbabilityTheory.IsItoProcess`, `ProbabilityTheory.isItoProcess_iff`,
  `ProbabilityTheory.IsItoProcess.stronglyAdapted_X`, `ProbabilityTheory.IsItoProcess.const`,
  `ProbabilityTheory.IsItoProcess.of_brownian`, `ProbabilityTheory.IsItoProcess.add`,
  `ProbabilityTheory.IsItoProcess.stoppedProcess`.
* `ProbabilityTheory.ito_simple_sigma_of_bdd`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Stopping-time predictability and cumulative-drift helpers -/

section PrivatePredictableHelpers

private lemma isStronglyPredictable_stoppedProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} (hX : IsStronglyPredictable ℱ X)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    IsStronglyPredictable ℱ (stoppedProcess X τ) := by
  classical
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ if τ ω < (t : WithTop ℝ≥0) then stoppedValue X τ ω else 0
  have hY : IsStronglyPredictable ℱ Y := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hgt_meas : MeasurableSet {(p : ℝ≥0 × Ω) | τ p.2 < (p.1 : WithTop ℝ≥0)} := by
      have heq : {(p : ℝ≥0 × Ω) | τ p.2 < (p.1 : WithTop ℝ≥0)} =
          {(p : ℝ≥0 × Ω) | (p.1 : WithTop ℝ≥0) ≤ τ p.2}ᶜ := by
        ext ⟨t, ω⟩; exact (not_le (a := (t : WithTop ℝ≥0)) (b := τ ω)).symm
      rw [heq]; exact hτ.measurableSet_predictable_ge.compl
    refine Measurable.stronglyMeasurable fun S hS ↦ ?_
    have hA : MeasurableSet
        {(p : ℝ≥0 × Ω) | τ p.2 < (p.1 : WithTop ℝ≥0) ∧ stoppedValue X τ p.2 ∈ S} := by
      have hunion : {(p : ℝ≥0 × Ω) | τ p.2 < (p.1 : WithTop ℝ≥0) ∧ stoppedValue X τ p.2 ∈ S} =
          ⋃ q : ℚ, Ioi ((q : ℝ).toNNReal) ×ˢ
            (stoppedValue X τ ⁻¹' S ∩ {ω | τ ω ≤ (((q : ℝ).toNNReal : ℝ≥0) : WithTop ℝ≥0)}) := by
        ext ⟨t, ω⟩
        simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_Ioi, mem_inter_iff, mem_preimage]
        refine ⟨fun ⟨hlt, hmem⟩ ↦ ?_,
          fun ⟨q, hqt, hmem, hτq⟩ ↦ ⟨hτq.trans_lt (WithTop.coe_lt_coe.mpr hqt), hmem⟩⟩
        cases hτw : τ ω with
        | top => exact absurd (hτw ▸ hlt) (not_lt_of_ge le_top)
        | coe u =>
          rw [hτw, WithTop.coe_lt_coe] at hlt
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hlt)
          have hq0 : (0 : ℝ) ≤ q := u.coe_nonneg.trans hq1.le
          refine ⟨q, ?_, hmem, ?_⟩
          · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0]; exact hq2
          · rw [WithTop.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]; exact hq1.le
      rw [hunion]
      exact MeasurableSet.iUnion fun q ↦ measurableSet_predictable_Ioi_prod
        (measurableSet_preimage_stoppedValue_inter hX.isStronglyProgressive hτ hS
          ((q : ℝ).toNNReal))
    have hpre : Function.uncurry Y ⁻¹' S =
        {(p : ℝ≥0 × Ω) | τ p.2 < (p.1 : WithTop ℝ≥0) ∧ stoppedValue X τ p.2 ∈ S} ∪
          if (0 : ℝ) ∈ S then {(p : ℝ≥0 × Ω) | τ p.2 < (p.1 : WithTop ℝ≥0)}ᶜ else ∅ := by
      ext ⟨t, ω⟩
      simp only [mem_preimage, Function.uncurry, Y, mem_union, mem_ofPred_eq]
      by_cases hlt : τ ω < (t : WithTop ℝ≥0) <;> by_cases h0 : (0 : ℝ) ∈ S
      · rw [ite_eq_left hlt, ite_eq_left h0]; simp only [mem_compl_iff, mem_ofPred_eq]; tauto
      · rw [ite_eq_left hlt, ite_eq_right h0]; simp only [mem_empty_iff_false]; tauto
      · rw [ite_eq_right hlt, ite_eq_left h0]; simp only [mem_compl_iff, mem_ofPred_eq]; tauto
      · rw [ite_eq_right hlt, ite_eq_right h0]; simp only [mem_empty_iff_false]; tauto
    rw [hpre]; refine hA.union ?_; split_ifs; exacts [hgt_meas.compl, MeasurableSet.empty]
  have hsum : stoppedProcess X τ =
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then X t ω else 0) + Y := by
    ext t ω; simp only [Pi.add_apply, Y]
    by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · rw [stoppedProcess_eq_of_le hle, ite_eq_left hle, ite_eq_right (not_lt_of_ge hle), add_zero]
    · have hlt := lt_of_not_ge hle
      rw [ite_eq_right hle, ite_eq_left hlt, zero_add, stoppedProcess_eq_of_ge hlt.le]; rfl
  rw [hsum]; exact (hX.ite_le hτ).add hY

private lemma integral_Ioc_ite_le_eq_stoppedProcess {Ω : Type*} {f : ℝ≥0 → Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} (t : ℝ≥0) (ω : Ω) :
    (∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ τ ω then f s ω else 0) ∂nnvolume) =
      stoppedProcess (fun u ω' ↦ ∫ s in Ioc 0 u, f s ω' ∂nnvolume) τ t ω := by
  by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
  · rw [stoppedProcess_eq_of_le hle]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ hs ↦
      ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hle)
  · have hlt := lt_of_not_ge hle
    cases hτ : τ ω with
    | top => exact absurd (hτ ▸ le_top) hle
    | coe u =>
      have hut : u ≤ t := WithTop.coe_le_coe.mp (hτ ▸ hlt.le)
      rw [stoppedProcess_eq_of_ge hlt.le, show (τ ω).untopA = u by rw [hτ]; rfl,
        ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1 with s
      by_cases hs : s ∈ Ioc 0 u
      · rw [indicator_of_mem (show s ∈ Ioc 0 t from ⟨hs.1, hs.2.trans hut⟩),
          indicator_of_mem hs, ite_eq_left (WithTop.coe_le_coe.mpr hs.2)]
      · rw [indicator_of_notMem hs]
        by_cases hst : s ∈ Ioc 0 t
        · rw [indicator_of_mem hst, ite_eq_right (fun h ↦ hs ⟨hst.1, WithTop.coe_le_coe.mp h⟩)]
        · rw [indicator_of_notMem hst]

private lemma integrableOn_ite_le {Ω : Type*} {f : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
    {T : ℝ≥0} {ω : Ω} (hf : IntegrableOn (fun s ↦ f s ω) (Ioc 0 T) nnvolume) :
    IntegrableOn (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ τ ω then f s ω else 0)
      (Ioc 0 T) nnvolume := by
  cases hτ : τ ω with
  | top => simpa only [le_top, ↓reduceIte] using hf
  | coe u =>
    rw [show (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) then f s ω else 0) =
        (Iic u).indicator (fun s ↦ f s ω) by
      ext s; simp only [WithTop.coe_le_coe, indicator_apply, mem_Iic]]
    exact hf.indicator measurableSet_Iic

end PrivatePredictableHelpers

/-! ### 1. Canonical 1D continuous Brownian Itô processes -/

namespace ProbabilityTheory

section ItoProcessDef

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}

/-- **One-dimensional continuous Brownian Itô process**: `X` is a strongly predictable, `P`-a.s.
continuous process relative to an a.s. continuous filtered Brownian motion `(ℱ, W, P)` with
strongly predictable locally Lebesgue-integrable drift `μ` and locally Brownian-integrable
diffusion `σ`, satisfying `X_t = X_0 + ∫_0^t μ_s ds + ∫_0^t σ_s dW_s` up to
`P`-indistinguishability. -/
structure IsItoProcess (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (X μ σ : ℝ≥0 → Ω → ℝ) : Prop where
  isFilteredPreBrownian : IsFilteredPreBrownianReal ℱ W P
  ae_continuous_W : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)
  isStronglyPredictable_X : IsStronglyPredictable ℱ X
  ae_continuous_X : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)
  stronglyPredictable_drift : IsStronglyPredictable ℱ μ
  ae_integrableOn_drift : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μ s ω) (Ioc 0 T) nnvolume
  locallyBrownianIntegrable_diff : LocallyBrownianIntegrable ℱ P σ
  eq_indist : X ≡ᵐ[P] fun t ω ↦
    X 0 ω + (∫ s in Ioc 0 t, μ s ω ∂nnvolume) + isFilteredPreBrownian.localItoIntegral σ t ω

/-- Definitional `↔` characterization of `ProbabilityTheory.IsItoProcess`. -/
@[simp, grind =]
theorem isItoProcess_iff :
    IsItoProcess ℱ W P X μ σ ↔
      ∃ hW : IsFilteredPreBrownianReal ℱ W P,
        (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧ IsStronglyPredictable ℱ X ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧ IsStronglyPredictable ℱ μ ∧
        (∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μ s ω) (Ioc 0 T) nnvolume) ∧
        LocallyBrownianIntegrable ℱ P σ ∧
        X ≡ᵐ[P] fun t ω ↦
          X 0 ω + (∫ s in Ioc 0 t, μ s ω ∂nnvolume) + hW.localItoIntegral σ t ω :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Strong adaptedness of a continuous Itô process. -/
theorem IsItoProcess.stronglyAdapted_X (hX : IsItoProcess ℱ W P X μ σ) : StronglyAdapted ℱ X :=
  hX.isStronglyPredictable_X.stronglyAdapted

/-- Any `ℱ 0`-measurable time-constant process is an Itô process with zero drift and diffusion. -/
theorem IsItoProcess.const (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ 0] ξ) :
    IsItoProcess ℱ W P (fun _ ω ↦ ξ ω) 0 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨hW, hc, ((locallyBrownianIntegrable_const_iff (P := P)).mpr hξ).isStronglyPredictable,
    .of_forall fun _ ↦ continuous_const, stronglyMeasurable_const,
    .of_forall fun _ _ ↦ integrableOn_zero,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t; simp [h0 t]

/-- A strongly predictable filtered Brownian motion `W` is an Itô process with drift `0` and
diffusion `1`. -/
theorem IsItoProcess.of_brownian (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W) :
    IsItoProcess ℱ W P W 0 1 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨hW, hc, hWp, hc, stronglyMeasurable_const, .of_forall fun _ _ ↦ integrableOn_zero,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.eval_zero_ae_eq_zero, hW.localItoIntegral_one_indist hc] with ω h0 h1 t
  simp [h0, h1 t]

/-- The sum of two continuous Itô processes driven by `(ℱ, W, P)` is a continuous Itô process with
summed drift and summed diffusion. -/
theorem IsItoProcess.add {X₁ μ₁ σ₁ X₂ μ₂ σ₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoProcess ℱ W P X₁ μ₁ σ₁) (h₂ : IsItoProcess ℱ W P X₂ μ₂ σ₂) :
    IsItoProcess ℱ W P (X₁ + X₂) (μ₁ + μ₂) (σ₁ + σ₂) := by
  have hW := h₁.isFilteredPreBrownian
  refine ⟨hW, h₁.ae_continuous_W, h₁.isStronglyPredictable_X.add h₂.isStronglyPredictable_X,
    by filter_upwards [h₁.ae_continuous_X, h₂.ae_continuous_X] with _ c1 c2; exact c1.add c2,
    h₁.stronglyPredictable_drift.add h₂.stronglyPredictable_drift,
    by filter_upwards [h₁.ae_integrableOn_drift, h₂.ae_integrableOn_drift] with _ i1 i2 T
       exact (i1 T).add (i2 T),
    h₁.locallyBrownianIntegrable_diff.add h₂.locallyBrownianIntegrable_diff, ?_⟩
  filter_upwards [h₁.eq_indist, h₂.eq_indist, h₁.ae_integrableOn_drift, h₂.ae_integrableOn_drift,
    hW.localItoIntegral_add_indist h₁.ae_continuous_W h₁.locallyBrownianIntegrable_diff
      h₂.locallyBrownianIntegrable_diff] with ω e1 e2 i1 i2 hadd t
  simp only [Pi.add_apply] at e1 e2 hadd ⊢
  rw [e1 t, e2 t, integral_add (i1 t) (i2 t), hadd t]; ring

/-- Stopping a continuous Itô process at any `ℱ`-stopping time `τ` yields a continuous Itô process
with drift and diffusion cut off after `τ`. -/
theorem IsItoProcess.stoppedProcess (hX : IsItoProcess ℱ W P X μ σ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    IsItoProcess ℱ W P (MeasureTheory.stoppedProcess X τ)
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then μ t ω else 0)
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then σ t ω else 0) := by
  have hW := hX.isFilteredPreBrownian
  refine ⟨hW, hX.ae_continuous_W,
    isStronglyPredictable_stoppedProcess hX.isStronglyPredictable_X hτ,
    hX.ae_continuous_X.mono fun _ hc ↦ continuous_stoppedProcess hc τ,
    hX.stronglyPredictable_drift.ite_le hτ,
    hX.ae_integrableOn_drift.mono fun _ hi T ↦ integrableOn_ite_le (hi T),
    hX.locallyBrownianIntegrable_diff.ite_le hτ, ?_⟩
  filter_upwards [hX.eq_indist,
    hW.stoppedProcess_localItoIntegral_indist hX.ae_continuous_W
      hX.locallyBrownianIntegrable_diff hτ] with ω hω hstop t
  have h0 : MeasureTheory.stoppedProcess X τ 0 ω = X 0 ω :=
    stoppedProcess_eq_of_le
      (show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω from WithTop.coe_zero (α := ℝ≥0) ▸ bot_le)
  rw [integral_Ioc_ite_le_eq_stoppedProcess, ← hstop t, h0]
  by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
  · simp only [stoppedProcess_eq_of_le hle]; exact hω t
  · have hlt := lt_of_not_ge hle
    simp only [stoppedProcess_eq_of_ge hlt.le]; exact hω (τ ω).untopA

end ItoProcessDef

end ProbabilityTheory

/-! ### 2. Single-interval and simple-diffusion Itô-formula building blocks -/

section SimpleItoPrivate

private lemma continuous_deriv_deriv_of_contDiff_two {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) :
    Continuous (deriv (deriv G)) := (hG.deriv' (n := 1)).continuous_deriv_one

private noncomputable def mulIdStieltjes (c : ℝ) (hc : 0 ≤ c) : StieltjesFunction ℝ where
  toFun x := c * x
  mono' _ _ h := mul_le_mul_of_nonneg_left h hc
  right_continuous' _ := (continuous_const.mul continuous_id).continuousWithinAt

private lemma mulIdStieltjes_measure (c : ℝ) (hc : 0 ≤ c) :
    (mulIdStieltjes c hc).measure = ENNReal.ofReal c • volume := by
  refine Measure.ext_of_Ioc _ _ fun a b _ ↦ ?_
  rw [StieltjesFunction.measure_Ioc, smul_apply, smul_eq_mul, Real.volume_Ioc,
    ← ENNReal.ofReal_mul hc]
  dsimp [mulIdStieltjes]; rw [mul_sub]

private lemma hasPathwiseQuadVarAlong_const_mul_id {B : ℝ → ℝ} {a b c : ℝ}
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hB : HasPathwiseQuadVarAlong B StieltjesFunction.id a b l τ) :
    HasPathwiseQuadVarAlong (fun r ↦ c * B r) (mulIdStieltjes (c ^ 2) (sq_nonneg c)) a b l τ := by
  rw [hasPathwiseQuadVarAlong_iff] at hB ⊢
  obtain ⟨hBc, _, hτ, hδ, hqv⟩ := hB
  refine ⟨continuousOn_const.mul hBc, (continuous_const.mul continuous_id).continuousOn,
    hτ, hδ, fun h hh ↦ ?_⟩
  have hlim := (hqv h hh).const_mul (c ^ 2)
  rw [← Real.volume_eq_stieltjes_id] at hlim
  rw [mulIdStieltjes_measure, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (sq_nonneg c), smul_eq_mul]
  exact hlim.congr fun k ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma map_coe_nnvolume_Ioc (u v : ℝ≥0) :
    (nnvolume.restrict (Ioc u v)).map (fun s : ℝ≥0 ↦ (s : ℝ)) =
      volume.restrict (Ioc (u : ℝ) v) := by
  have h1 : nnvolume.restrict (Ioc u v) = (timeMeasure v).restrict (Ioc u v) := by
    rw [timeMeasure_def, ← nnvolume_def,
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_left zero_le)]
  have hpre : ((fun s : ℝ≥0 ↦ (s : ℝ)) ⁻¹' Ioc (u : ℝ) v) = Ioc u v := by
    ext s; simp only [mem_preimage, mem_Ioc, NNReal.coe_lt_coe, NNReal.coe_le_coe]
  rw [h1, ← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
    map_coe_timeMeasure v, Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_left u.coe_nonneg)]

private lemma indicator_translate_nnvolume {u v : ℝ≥0} (huv : u ≤ v) (f : ℝ≥0 → ℝ) (r : ℝ) :
    (Ioc (u : ℝ) v).indicator (fun x : ℝ ↦ f x.toNNReal) ((u : ℝ) + r) =
      (Ioc (0 : ℝ) ((v - u : ℝ≥0) : ℝ)).indicator (fun y : ℝ ↦ f (u + y.toNNReal)) r := by
  by_cases hr : r ∈ Ioc (0 : ℝ) ((v - u : ℝ≥0) : ℝ)
  · have hmem : (u : ℝ) + r ∈ Ioc (u : ℝ) v :=
      ⟨by linarith [hr.1], by have := hr.2; rw [NNReal.coe_sub huv] at this; linarith⟩
    rw [indicator_of_mem hr, indicator_of_mem hmem]
    congr 1; ext; simp [Real.coe_toNNReal _ hr.1.le,
      Real.coe_toNNReal _ (add_nonneg u.coe_nonneg hr.1.le)]
  · have hnot : (u : ℝ) + r ∉ Ioc (u : ℝ) v := fun h ↦ hr ⟨by linarith [h.1], by
      rw [NNReal.coe_sub huv]; linarith [h.2]⟩
    rw [indicator_of_notMem hr, indicator_of_notMem hnot]

private lemma integral_Ioc_translate_nnvolume {u v : ℝ≥0} (huv : u ≤ v) {f : ℝ≥0 → ℝ} :
    ∫ r in Ioc (0 : ℝ) ((v - u : ℝ≥0) : ℝ), f (u + r.toNNReal) =
      ∫ s in Ioc u v, f s ∂nnvolume := by
  have hmap := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := nnvolume.restrict (Ioc u v)) (g := fun x : ℝ ↦ f x.toNNReal)
  rw [map_coe_nnvolume_Ioc] at hmap
  have h1 : ∫ s in Ioc u v, f s ∂nnvolume = ∫ x in Ioc (u : ℝ) v, f x.toNNReal := by
    rw [hmap]; exact integral_congr_ae (.of_forall fun s ↦ by simp [Real.toNNReal_coe])
  rw [h1, ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
    ← MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun x : ℝ ↦ (Ioc (u : ℝ) v).indicator (fun y ↦ f y.toNNReal) x) (u : ℝ)]
  exact integral_congr_ae (.of_forall fun r ↦ (indicator_translate_nnvolume huv f r).symm)

private lemma integrableOn_translate_nnvolume {u v : ℝ≥0} (huv : u ≤ v) {f : ℝ≥0 → ℝ}
    (hf : IntegrableOn f (Ioc u v) nnvolume) :
    IntegrableOn (fun r : ℝ ↦ f (u + r.toNNReal)) (Ioc (0 : ℝ) ((v - u : ℝ≥0) : ℝ)) volume := by
  have h1 : IntegrableOn (fun x : ℝ ↦ f x.toNNReal) (Ioc (u : ℝ) v) volume := by
    rw [IntegrableOn, ← map_coe_nnvolume_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff]
    exact hf.congr_fun (fun s _ ↦ by simp [Function.comp_apply, Real.toNNReal_coe])
      measurableSet_Ioc
  have h2 : Integrable (fun r : ℝ ↦ (Ioc (u : ℝ) v).indicator (fun x : ℝ ↦ f x.toNNReal)
      ((u : ℝ) + r)) volume :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr h1).comp_add_left (u : ℝ)
  exact (integrable_indicator_iff measurableSet_Ioc).mp
    (h2.congr (.of_forall fun r ↦ indicator_translate_nnvolume huv f r))

private lemma continuousOn_and_boundedVariationOn_integral {d : ℝ≥0} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc 0 (d : ℝ)) volume) (c : ℝ) :
    ContinuousOn (fun r ↦ c + ∫ s in Ioc 0 r, f s) (Icc 0 (d : ℝ)) ∧
      BoundedVariationOn (fun r ↦ c + ∫ s in Ioc 0 r, f s) (Icc 0 (d : ℝ)) := by
  let A (r : ℝ) : ℝ := c + ∫ s in Ioc 0 r, f s
  let V (r : ℝ) : ℝ := ∫ s in Ioc 0 r, |f s|
  have hf_abs : IntegrableOn (fun s ↦ |f s|) (Ioc 0 (d : ℝ)) volume :=
    hf.norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _)
  have hsub {x y : ℝ} (hx : x ∈ Icc 0 (d : ℝ)) (hy : y ∈ Icc 0 (d : ℝ)) (hxy : x ≤ y) :
      A y - A x = ∫ s in Ioc x y, f s ∧ V y - V x = ∫ s in Ioc x y, |f s| := by
    have hu := Ioc_union_Ioc_eq_Ioc hx.1 hxy
    have hdisj : Disjoint (Ioc 0 x) (Ioc x y) := Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hA : ∫ s in Ioc 0 y, f s = (∫ s in Ioc 0 x, f s) + ∫ s in Ioc x y, f s := by
      rw [← hu]; exact setIntegral_union hdisj measurableSet_Ioc
        (hf.mono_set (Ioc_subset_Ioc_right hx.2)) (hf.mono_set (Ioc_subset_Ioc hx.1 hy.2))
    have hV : V y = V x + ∫ s in Ioc x y, |f s| := by
      dsimp [V]; rw [← hu]; exact setIntegral_union hdisj measurableSet_Ioc
        (hf_abs.mono_set (Ioc_subset_Ioc_right hx.2)) (hf_abs.mono_set (Ioc_subset_Ioc hx.1 hy.2))
    exact ⟨by dsimp [A]; linarith, by linarith⟩
  have hcont : ContinuousOn A (Icc 0 (d : ℝ)) :=
    (continuousOn_const.add
      (intervalIntegral.continuousOn_primitive_Icc (hf.congr_set_ae Ioc_ae_eq_Icc.symm))).congr
      fun r _ ↦ by dsimp [A]; rw [setIntegral_congr_set Ioc_ae_eq_Icc]
  have hV_mono : MonotoneOn V (Icc 0 (d : ℝ)) := fun x hx y hy hxy ↦ by
    have hnn : 0 ≤ ∫ s in Ioc x y, |f s| := integral_nonneg fun _ ↦ abs_nonneg _
    linarith [(hsub hx hy hxy).2]
  have hV_bv : BoundedVariationOn V (Icc 0 (d : ℝ)) :=
    hV_mono.boundedVariationOn fun x hx ↦ by
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
      exact hV_mono hx ⟨d.coe_nonneg, le_rfl⟩ hx.2
  have hA_le : eVariationOn A (Icc 0 (d : ℝ)) ≤ eVariationOn V (Icc 0 (d : ℝ)) := by
    refine iSup_le fun p ↦ (Finset.sum_le_sum fun i _ ↦ ?_).trans
      (eVariationOn.sum_le p.2.2.1 p.2.2.2)
    have h1 := p.2.2.2 i; have h2 := p.2.2.2 (i + 1); have hle := p.2.2.1 (Nat.le_succ i)
    obtain ⟨hAeq, hVeq⟩ := hsub h1 h2 hle
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, hAeq,
      abs_of_nonneg (sub_nonneg.mpr (hV_mono h1 h2 hle)), hVeq]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f)
  exact ⟨hcont, ne_top_of_le_ne_top hV_bv hA_le⟩

private lemma existsUnique_Ioc_of_monotone {α : Type*} [LinearOrder α] {n : ℕ} {τ : ℕ → α}
    (hτ : MonotoneOn τ (Iic n)) {s : α} (hs : s ∈ Ioc (τ 0) (τ n)) :
    ∃ i < n, s ∈ Ioc (τ i) (τ (i + 1)) ∧ ∀ j < n, s ∈ Ioc (τ j) (τ (j + 1)) → j = i := by
  have hex : ∃ i < n, s ∈ Ioc (τ i) (τ (i + 1)) := by
    by_contra hnone; push Not at hnone
    have hlt (k : ℕ) (hk : k ≤ n) : τ k < s := by
      induction k with
      | zero => exact hs.1
      | succ m ih => exact lt_of_not_ge fun hge ↦ hnone m hk ⟨ih (Nat.le_of_succ_le hk), hge⟩
    exact not_lt_of_ge hs.2 (hlt n le_rfl)
  obtain ⟨i, hi, hsi⟩ := hex
  refine ⟨i, hi, hsi, fun j hj hsj ↦ ?_⟩
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_ge (hsj.2.trans (hτ (Nat.succ_le_of_lt hj) hi.le hlt)) hsi.1
  · exact not_lt_of_ge (hsi.2.trans (hτ (Nat.succ_le_of_lt hi) hj.le hgt)) hsj.1

private lemma tendsto_sum_drift_integral {d : ℝ≥0} {h f : ℝ → ℝ}
    (hh : ContinuousOn h (Icc 0 (d : ℝ))) (hf : IntegrableOn f (Ioc 0 (d : ℝ)) volume)
    {N : ℕ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ0 : ∀ k, τ k 0 = 0)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = d)
    {δ : ℕ → ℝ} (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i : Fin (N k), h (τ k i.castSucc) *
        ((∫ s in Ioc 0 (τ k i.succ), f s) - (∫ s in Ioc 0 (τ k i.castSucc), f s)))
      atTop (𝓝 (∫ s in Ioc 0 (d : ℝ), h s * f s)) := by
  have hmem (k : ℕ) (j : Fin (N k + 1)) : τ k j ∈ Icc 0 (d : ℝ) :=
    ⟨hτ0 k ▸ hτ_mono k (Fin.zero_le j), hτ_last k ▸ hτ_mono k (Fin.le_last j)⟩
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  let C : ℝ := max C₀ 0
  let g (k : ℕ) (s : ℝ) : ℝ := ∑ i : Fin (N k),
    (Ioc (τ k i.castSucc) (τ k i.succ)).indicator (fun r ↦ h (τ k i.castSucc) * f r) s
  have hcell (k : ℕ) {s : ℝ} (hs : s ∈ Ioc 0 (d : ℝ)) :
      ∃ i₀ : Fin (N k), s ∈ Ioc (τ k i₀.castSucc) (τ k i₀.succ) ∧
        g k s = h (τ k i₀.castSucc) * f s := by
    let t' (j : ℕ) : ℝ := τ k ⟨min j (N k), Nat.lt_succ_of_le (min_le_right _ _)⟩
    have ht'_mo : MonotoneOn t' (Iic (N k)) := fun i _ j _ hij ↦
      hτ_mono k (Fin.mk_le_mk.mpr (min_le_min_right _ hij))
    have ht'0 : t' 0 = 0 := by simpa [t'] using hτ0 k
    have ht'N : t' (N k) = d := by simpa [t', Fin.last] using hτ_last k
    obtain ⟨i, hi, hsi, huniq⟩ := existsUnique_Ioc_of_monotone ht'_mo (by rwa [ht'0, ht'N])
    let i₀ : Fin (N k) := ⟨i, hi⟩
    have ht'_eq (j : Fin (N k)) : t' j.1 = τ k j.castSucc ∧ t' (j.1 + 1) = τ k j.succ :=
      ⟨by dsimp [t']; congr 1; exact Fin.ext (min_eq_left j.isLt.le),
       by dsimp [t']; congr 1; exact Fin.ext (min_eq_left (Nat.succ_le_of_lt j.isLt))⟩
    have hsi' : s ∈ Ioc (τ k i₀.castSucc) (τ k i₀.succ) := by
      rw [← (ht'_eq i₀).1, ← (ht'_eq i₀).2]; exact hsi
    refine ⟨i₀, hsi', ?_⟩
    dsimp [g]; rw [Finset.sum_eq_single i₀ (fun j _ hne ↦ indicator_of_notMem (fun hsj ↦
      hne (Fin.ext (huniq j.1 j.isLt (by rw [(ht'_eq j).1, (ht'_eq j).2]; exact hsj)))) _)
      (fun hm ↦ absurd (Finset.mem_univ i₀) hm), indicator_of_mem hsi']
  have hint_eq (k : ℕ) : (∫ s in Ioc 0 (d : ℝ), g k s) = ∑ i : Fin (N k), h (τ k i.castSucc) *
      ((∫ s in Ioc 0 (τ k i.succ), f s) - (∫ s in Ioc 0 (τ k i.castSucc), f s)) := by
    rw [integral_finsetSum _ fun i _ ↦ (hf.const_mul _).indicator measurableSet_Ioc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : Ioc (τ k i.castSucc) (τ k i.succ) ⊆ Ioc 0 (d : ℝ) :=
      Ioc_subset_Ioc (hmem k i.castSucc).1 (hmem k i.succ).2
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset hsub,
      integral_const_mul]
    have hadd : ∫ s in Ioc 0 (τ k i.succ), f s =
        (∫ s in Ioc 0 (τ k i.castSucc), f s) + ∫ s in Ioc (τ k i.castSucc) (τ k i.succ), f s := by
      rw [← Ioc_union_Ioc_eq_Ioc (hmem k i.castSucc).1 (hτ_mono k (Fin.castSucc_le_succ i))]
      exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hf.mono_set (Ioc_subset_Ioc_right (hmem k i.castSucc).2)) (hf.mono_set hsub)
    congr 1; linarith
  simp_rw [← hint_eq]
  refine tendsto_integral_of_dominated_convergence (fun s ↦ C * |f s|)
    (fun k ↦ Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (hf.aestronglyMeasurable.const_mul _).indicator measurableSet_Ioc)
    ((hf.norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _)).const_mul C)
    (fun k ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  · obtain ⟨i₀, _, hgs⟩ := hcell k hs
    rw [hgs, Real.norm_eq_abs, abs_mul]
    have hC1 : |h (τ k i₀.castSucc)| ≤ C₀ := by
      simpa only [Real.norm_eq_abs] using hC₀ _ (hmem k i₀.castSucc)
    exact mul_le_mul_of_nonneg_right (hC1.trans (le_max_left _ _)) (abs_nonneg _)
  · choose idx hidx_mem hidx_val using fun k ↦ hcell k hs
    have htau : Tendsto (fun k ↦ τ k (idx k).castSucc) atTop (𝓝[Icc 0 (d : ℝ)] s) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ by
            rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hidx_mem k).1.le)]
            exact (sub_le_sub_right (hidx_mem k).2 _).trans (hmesh k (idx k))) hδ))
        (.of_forall fun k ↦ hmem k (idx k).castSucc)
    exact (((hh s ⟨hs.1.le, hs.2⟩).tendsto.comp htau).mul_const (f s)).congr
      fun k ↦ (hidx_val k).symm

private lemma brownianIntegrable_ite_le_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {Y S : ℝ≥0 → Ω → ℝ} {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg : Continuous g) (hg_bdd : ∀ x, |g x| ≤ M)
    (hY : IsStronglyPredictable ℱ Y) (hS : BrownianIntegrable ℱ P S) (t : ℝ≥0) :
    BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ t then g (Y s ω) * S s ω else 0) := by
  have hmul : IsStronglyPredictable ℱ (fun s ω ↦ g (Y s ω) * S s ω) :=
    (hg.comp_stronglyMeasurable hY).mul hS.isStronglyPredictable
  have hp : IsStronglyPredictable ℱ (fun s ω ↦ if s ≤ t then g (Y s ω) * S s ω else 0) := by
    simpa only [Function.const_apply, WithTop.coe_le_coe] using
      hmul.ite_le (isStoppingTime_const ℱ t)
  refine ⟨hp, fun T ↦ ((hS.memLp T).const_mul M).mono
    (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM]
  dsimp [Function.uncurry]; by_cases hst : p.1 ≤ t
  · rw [ite_eq_left hst, abs_mul]; exact mul_le_mul_of_nonneg_right (hg_bdd _) (abs_nonneg _)
  · rw [ite_eq_right hst, abs_zero]; exact mul_nonneg hM (abs_nonneg _)

private lemma brownianIntegrable_Ioc_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    {g : ℝ → ℝ} {u v : ℝ≥0} {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hg : Continuous g) (hg_bdd : ∀ x, |g x| ≤ M) (hX : IsStronglyPredictable ℱ X)
    (hξ_sm : StronglyMeasurable[ℱ u] ξ) (hξ_bdd : ∀ ω, |ξ ω| ≤ K) :
    BrownianIntegrable ℱ P (fun s ω ↦ if s ∈ Ioc u v then g (X s ω) * ξ ω else 0) := by
  have h1 : IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Ioc u v then ξ ω else 0) := by
    have hsh := isStronglyPredictable_simpleHolding (ℱ := ℱ) (τ := fun i ↦ if i = 0 then u else v)
      (n := 1) (a := fun _ ↦ ξ) (fun i hi ↦ by
        have : i = 0 := Nat.lt_one_iff.mp hi; subst this; simpa using hξ_sm)
    rwa [show simpleHolding (fun i ↦ if i = 0 then u else v) 1 (fun _ ↦ ξ) =
        fun s ω ↦ if s ∈ Ioc u v then ξ ω else 0 by
      ext s ω; simp [simpleHolding_def, indicator_apply]] at hsh
  have hp : IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Ioc u v then g (X s ω) * ξ ω else 0) := by
    have hmul : IsStronglyPredictable ℱ
        (fun s ω ↦ g (X s ω) * (if s ∈ Ioc u v then ξ ω else 0)) :=
      (hg.comp_stronglyMeasurable hX).mul h1
    have heq : (fun s ω ↦ if s ∈ Ioc u v then g (X s ω) * ξ ω else 0) =
        fun s ω ↦ g (X s ω) * (if s ∈ Ioc u v then ξ ω else 0) := by
      ext s ω; split_ifs <;> ring
    rwa [heq]
  refine ⟨hp, fun T ↦ (memLp_const (M * K)).mono
    (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hM hK)]
  dsimp [Function.uncurry]; by_cases hs : p.1 ∈ Ioc u v
  · rw [ite_eq_left hs, abs_mul]; exact mul_le_mul (hg_bdd _) (hξ_bdd _) (abs_nonneg _) hM
  · rw [ite_eq_right hs, abs_zero]; exact mul_nonneg hM hK

private lemma ito_single_interval_drift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W X μ : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ} {G : ℝ → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {u v t : ℝ≥0} (huv : u ≤ v) (hvt : v ≤ t) {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hμ_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μ s ω) (Ioc 0 T) nnvolume)
    (hξ_sm : StronglyMeasurable[ℱ u] ξ) (hξ_bdd : ∀ ω, |ξ ω| ≤ K)
    (hX_eq : ∀ᵐ ω ∂P, ∀ s ∈ Icc u v,
      X s ω = X u ω + (∫ r in Ioc u s, μ r ω ∂nnvolume) + ξ ω * (W s ω - W u ω))
    (hG : ContDiff ℝ 2 G) (hG'_bdd : ∀ x, |deriv G x| ≤ M) :
    (fun ω ↦ G (X v ω) - G (X u ω)) =ᵐ[P] fun ω ↦
      (∫ s in Ioc u v, (deriv G (X s ω) * μ s ω +
        (1 / 2) * deriv (deriv G) (X s ω) * ξ ω ^ 2) ∂nnvolume) +
      hW.itoIntegral (fun s ω' ↦ if s ∈ Ioc u v then deriv G (X s ω') * ξ ω' else 0) t ω := by
  classical
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ∈ Ioc u v then deriv G (X s ω) * ξ ω else 0
  have hG'_cont : Continuous (deriv G) := hG.continuous_deriv (by norm_num)
  have hG''_cont : Continuous (deriv (deriv G)) := continuous_deriv_deriv_of_contDiff_two hG
  have hH_bi : BrownianIntegrable ℱ P H :=
    brownianIntegrable_Ioc_mul hK hM hG'_cont hG'_bdd hX_pred hξ_sm hξ_bdd
  rcases eq_or_lt_of_le huv with rfl | _
  · have hH0 : (fun s ω' ↦ if s ∈ Ioc u u then deriv G (X s ω') * ξ ω' else 0) = 0 := by
      ext s ω; simp
    filter_upwards [hW.itoIntegral_zero_indist hc] with ω h0
    have h0t : hW.itoIntegral 0 t ω = 0 := h0 t
    rw [hH0, h0t]; simp
  · let d : ℝ≥0 := v - u
    have hd_eq : u + d = v := add_tsub_cancel_of_le huv
    let grid (m : ℕ) (i : Fin (m + 1 + 1)) : ℝ≥0 := (i : ℝ≥0) * d / (m + 1 : ℝ≥0)
    have hgrid_mono (m : ℕ) : Monotone (grid m) := fun i j hij ↦
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le) zero_le
    have hgrid_last (m : ℕ) : grid m (Fin.last (m + 1)) = d := by
      dsimp [grid]; simp only [Nat.cast_add, Nat.cast_one]
      rw [mul_comm, mul_div_cancel_right₀ _ (by positivity)]
    have hδ : Tendsto (fun m : ℕ ↦ (d : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmesh_g (m : ℕ) (i : Fin (m + 1)) :
        (grid m i.succ : ℝ) - (grid m i.castSucc : ℝ) ≤ (d : ℝ) / ((m : ℝ) + 1) := by
      dsimp [grid]; push_cast
      have : ((i.1 : ℝ) + 1) * d / ((m : ℝ) + 1) - (i.1 : ℝ) * d / ((m : ℝ) + 1) =
          (d : ℝ) / ((m : ℝ) + 1) := by ring
      rw [this]
    obtain ⟨φ, hφ, hqv_ae⟩ :=
      (hW.isBrownianReal_shiftedBrownian hc (isStoppingTime_const ℱ u)
        (.of_forall fun _ ↦ WithTop.coe_ne_top)).exists_strictMono_ae_hasPathwiseQuadVarAlong
        (T := d) (grid := grid) hgrid_mono (fun m ↦ by simp [grid]) hgrid_last hmesh_g hδ
    let σ (k i : ℕ) : ℝ≥0 := u + min (i : ℝ≥0) (φ k + 1 : ℝ≥0) * d / (φ k + 1 : ℝ≥0)
    let h (k i : ℕ) (ω : Ω) : ℝ := deriv G (X (σ k i) ω) * ξ ω
    have hσ_mo (k : ℕ) : Monotone (σ k) := fun i j hij ↦
      add_le_add_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_min_right _ (Nat.cast_le.mpr hij)) zero_le) zero_le) u
    have hσ0 (k : ℕ) : σ k 0 = u := by simp [σ]
    have hσ_last (k : ℕ) : σ k (φ k + 1) = v := by
      dsimp [σ]; rw [show min ((φ k + 1 : ℕ) : ℝ≥0) (φ k + 1 : ℝ≥0) = (φ k + 1 : ℝ≥0) by
        push_cast; exact min_self _, mul_comm, mul_div_cancel_right₀ _ (by positivity), hd_eq]
    have hσ_mem (k i : ℕ) : σ k i ∈ Icc u v :=
      ⟨hσ0 k ▸ hσ_mo k (Nat.zero_le i), hσ_last k ▸ by
        by_cases hi : i ≤ φ k + 1
        · exact hσ_mo k hi
        · dsimp [σ]
          rw [min_eq_right (by exact_mod_cast le_of_not_ge hi),
            show min ((φ k + 1 : ℕ) : ℝ≥0) ((φ k : ℝ≥0) + 1) = (φ k : ℝ≥0) + 1 by
              push_cast; exact min_self _]⟩
    have hh_sm (k i : ℕ) (_ : i < φ k + 1) : StronglyMeasurable[ℱ (σ k i)] (h k i) :=
      (hG'_cont.comp_stronglyMeasurable (hX_pred.stronglyAdapted (σ k i))).mul
        (hξ_sm.mono (ℱ.mono (hσ_mem k i).1))
    have hh_L2 (k i : ℕ) (_ : i < φ k + 1) : MemLp (h k i) 2 P :=
      (memLp_const (M * K)).mono ((hh_sm k i ‹_›).mono (ℱ.le _)).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hM hK), abs_mul]
          exact mul_le_mul (hG'_bdd _) (hξ_bdd _) (abs_nonneg _) hM)
    have hFollmer_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ simpleGains (σ k) (φ k + 1) (h k) W t ω) atTop
        (𝓝 (G (X v ω) - G (X u ω) - ∫ s in Ioc u v, (deriv G (X s ω) * μ s ω +
          (1 / 2) * deriv (deriv G) (X s ω) * ξ ω ^ 2) ∂nnvolume)) := by
      filter_upwards [hqv_ae, hX_eq, hX_cont, hμ_int] with ω hqv hXω hcont hμω
      let B (r : ℝ) : ℝ := shiftedBrownian W (fun _ ↦ u) r.toNNReal ω
      let f (r : ℝ) : ℝ := μ (u + r.toNNReal) ω
      let A (r : ℝ) : ℝ := X u ω + ∫ s in Ioc 0 r, f s
      let Y (r : ℝ) : ℝ := ξ ω * B r + A r
      have hf_int : IntegrableOn f (Ioc 0 (d : ℝ)) volume :=
        integrableOn_translate_nnvolume huv ((hμω v).mono_set (Ioc_subset_Ioc_left zero_le))
      obtain ⟨hA_cont, hA_bv⟩ := continuousOn_and_boundedVariationOn_integral hf_int (X u ω)
      have hB_eq (r : ℝ) : B r = W (u + r.toNNReal) ω - W u ω := by
        simpa [B, add_comm] using shiftedBrownian_const W u r.toNNReal ω
      have hY_eq (r : ℝ) (hr0 : 0 ≤ r) (hrd : r ≤ d) : Y r = X (u + r.toNNReal) ω := by
        have hmem : u + r.toNNReal ∈ Icc u v :=
          ⟨le_self_add, by
            rw [← hd_eq]; exact add_le_add_right (Real.toNNReal_le_iff_le_coe.mpr hrd) u⟩
        have hI : ∫ s in Ioc 0 r, f s = ∫ s in Ioc u (u + r.toNNReal), μ s ω ∂nnvolume := by
          have htr := integral_Ioc_translate_nnvolume (le_self_add : u ≤ u + r.toNNReal)
            (f := fun s ↦ μ s ω)
          rwa [add_tsub_cancel_left u _, Real.coe_toNNReal r hr0] at htr
        rw [hXω _ hmem]; dsimp [Y, A]; rw [hI, hB_eq]; ring
      have hY_qv : HasPathwiseQuadVarAlong Y (mulIdStieltjes (ξ ω ^ 2) (sq_nonneg _)) 0 d atTop
          (fun k i ↦ (grid (φ k) i : ℝ)) :=
        (hasPathwiseQuadVarAlong_const_mul_id hqv).add_of_boundedVariationOn
          d.coe_nonneg hA_cont hA_bv
      have hY_cont : ContinuousOn Y (Icc 0 (d : ℝ)) := (hasPathwiseQuadVarAlong_iff.mp hY_qv).1
      have hsub_lim := (hY_qv.tendsto_leftItoSum_comp d.coe_nonneg hG).sub <|
        tendsto_sum_drift_integral (hG'_cont.comp_continuousOn hY_cont) hf_int
          (fun k i j hij ↦ NNReal.coe_le_coe.mpr (hgrid_mono (φ k) hij))
          (fun k ↦ by simp [grid]) (fun k ↦ by simp [hgrid_last])
          (fun k i ↦ hmesh_g (φ k) i) (hδ.comp hφ.tendsto_atTop)
      have hY0 : Y 0 = X u ω := by simpa using hY_eq 0 le_rfl d.coe_nonneg
      have hYd : Y d = X v ω := by simpa [hd_eq] using hY_eq d d.coe_nonneg le_rfl
      have hi1 : ∫ r in Ioc 0 (d : ℝ), (deriv G ∘ Y) r * f r =
          ∫ s in Ioc u v, deriv G (X s ω) * μ s ω ∂nnvolume := by
        rw [← integral_Ioc_translate_nnvolume huv]
        exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
          dsimp [Function.comp_apply]; rw [hY_eq r hr.1.le hr.2]
      have hi2 : (1 / 2) * ∫ r in Ioc 0 (d : ℝ), deriv (deriv G) (Y r)
            ∂(mulIdStieltjes (ξ ω ^ 2) (sq_nonneg _)).measure =
          ∫ s in Ioc u v, (1 / 2) * deriv (deriv G) (X s ω) * ξ ω ^ 2 ∂nnvolume := by
        rw [mulIdStieltjes_measure, Measure.restrict_smul, integral_smul_measure,
          ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, ← integral_const_mul,
          ← integral_const_mul, ← integral_Ioc_translate_nnvolume huv]
        exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by rw [hY_eq r hr.1.le hr.2]; ring
      have hint1 : IntegrableOn (fun s ↦ deriv G (X s ω) * μ s ω) (Ioc u v) nnvolume :=
        (((hμω v).mono_set (Ioc_subset_Ioc_left zero_le)).norm.const_mul M).mono'
          ((hG'_cont.comp hcont).aestronglyMeasurable.mul
            ((hμω v).mono_set (Ioc_subset_Ioc_left zero_le)).aestronglyMeasurable)
          (.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hG'_bdd _) (abs_nonneg _))
      have hint2 : IntegrableOn (fun s ↦ (1 / 2) * deriv (deriv G) (X s ω) * ξ ω ^ 2)
          (Ioc u v) nnvolume :=
        ((continuous_const.mul (hG''_cont.comp hcont)).mul
          continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [hY0, hYd, hi1, hi2, sub_sub,
        add_comm (∫ s in Ioc u v, (1 / 2) * deriv (deriv G) (X s ω) * ξ ω ^ 2 ∂nnvolume),
        ← integral_add hint1 hint2] at hsub_lim
      refine hsub_lim.congr fun k ↦ ?_
      rw [simpleGains_def, ← Fin.sum_univ_eq_sum_range, leftItoSum_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hσi : σ k i.1 = u + grid (φ k) i.castSucc := by
        dsimp [σ, grid]; rw [min_eq_left (by exact_mod_cast le_of_lt i.isLt)]
      have hσs : σ k (i.1 + 1) = u + grid (φ k) i.succ := by
        dsimp [σ, grid]; rw [min_eq_left (by exact_mod_cast Nat.succ_le_of_lt i.isLt)]
      have hY_i : Y (grid (φ k) i.castSucc : ℝ) = X (σ k i.1) ω := by
        rw [hY_eq _ (grid (φ k) i.castSucc).coe_nonneg
          (NNReal.coe_le_coe.mpr (hgrid_last (φ k) ▸ hgrid_mono (φ k) (Fin.le_last _))),
          Real.toNNReal_coe, ← hσi]
      have hdiff : Y (grid (φ k) i.succ : ℝ) - Y (grid (φ k) i.castSucc : ℝ) -
          ((∫ s in Ioc 0 (grid (φ k) i.succ : ℝ), f s) -
            (∫ s in Ioc 0 (grid (φ k) i.castSucc : ℝ), f s)) =
          ξ ω * (W (min (σ k (i.1 + 1)) t) ω - W (min (σ k i.1) t) ω) := by
        dsimp [Y, A]
        rw [hB_eq, hB_eq, Real.toNNReal_coe, Real.toNNReal_coe, ← hσs, ← hσi,
          min_eq_left ((hσ_mem k (i.1 + 1)).2.trans hvt), min_eq_left ((hσ_mem k i.1).2.trans hvt)]
        ring
      dsimp only [Function.comp_apply, h]; rw [← mul_sub, hdiff, hY_i]; ring
    have hL2_hold : Tendsto (fun k ↦ ∫ p, (simpleHolding (σ k) (φ k + 1) (h k) p.1 p.2 -
        H p.1 p.2) ^ 2 ∂((timeMeasure t).prod P)) atTop (𝓝 0) := by
      have h0_int : (∫ _ : ℝ≥0 × Ω, (0 : ℝ) ∂((timeMeasure t).prod P)) = 0 := integral_zero _ _
      rw [← h0_int]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * (M * K)) ^ 2)
        (fun k ↦ (((isStronglyPredictable_simpleHolding (hh_sm k)).sub
          hH_bi.isStronglyPredictable).mono ℱ.predictable_le_prod).aestronglyMeasurable.pow 2)
        (integrable_const _) (fun k ↦ .of_forall fun p ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hb1 : |simpleHolding (σ k) (φ k + 1) (h k) p.1 p.2| ≤ M * K := by
          by_cases hs : p.1 ∈ Ioc u v
          · obtain ⟨i, hi, hsi, _⟩ := existsUnique_Ioc_of_monotone (n := φ k + 1)
              ((hσ_mo k).monotoneOn _) (by rwa [hσ0, hσ_last])
            rw [simpleHolding_of_mem_Ioc ((hσ_mo k).monotoneOn _) hi hsi, abs_mul]
            exact mul_le_mul (hG'_bdd _) (hξ_bdd _) (abs_nonneg _) hM
          · rw [simpleHolding_of_notMem_Ioc ((hσ_mo k).monotoneOn _) (by rwa [hσ0, hσ_last]),
              abs_zero]
            exact mul_nonneg hM hK
        have hb2 : |H p.1 p.2| ≤ M * K := by
          dsimp [H]; split_ifs
          · rw [abs_mul]; exact mul_le_mul (hG'_bdd _) (hξ_bdd _) (abs_nonneg _) hM
          · rw [abs_zero]; exact mul_nonneg hM hK
        have habs : |simpleHolding (σ k) (φ k + 1) (h k) p.1 p.2 - H p.1 p.2| ≤ 2 * (M * K) :=
          (abs_sub (simpleHolding (σ k) (φ k + 1) (h k) p.1 p.2) (H p.1 p.2)).trans
            (by linarith)
        nlinarith [sq_abs (simpleHolding (σ k) (φ k + 1) (h k) p.1 p.2 - H p.1 p.2),
          abs_nonneg (simpleHolding (σ k) (φ k + 1) (h k) p.1 p.2 - H p.1 p.2)]
      · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hX_cont] with ⟨s, ω⟩ hcont
        by_cases hs : s ∈ Ioc u v
        · choose idx hidx_lt hidx_mem _ using fun k ↦
            existsUnique_Ioc_of_monotone (n := φ k + 1) ((hσ_mo k).monotoneOn _)
              (by rwa [hσ0, hσ_last])
          have hσ_lim : Tendsto (fun k ↦ σ k (idx k)) atTop (𝓝 s) := by
            rw [← NNReal.tendsto_coe]
            refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
              (fun k ↦ ?_) (hδ.comp hφ.tendsto_atTop))
            rw [Real.norm_eq_abs, abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hidx_mem k).1.le))]
            have hstep : ((σ k (idx k + 1) : ℝ≥0) : ℝ) - (σ k (idx k) : ℝ) =
                (d : ℝ) / ((φ k : ℝ) + 1) := by
              dsimp [σ]
              rw [min_eq_left (by exact_mod_cast Nat.succ_le_of_lt (hidx_lt k)),
                min_eq_left (by exact_mod_cast (hidx_lt k).le)]
              push_cast; ring
            have hle : (s : ℝ) ≤ (σ k (idx k + 1) : ℝ) := NNReal.coe_le_coe.mpr (hidx_mem k).2
            dsimp only [Function.comp_apply]
            linarith
          have hH_val : H s ω = deriv G (X s ω) * ξ ω := by dsimp [H]; exact ite_eq_left hs
          have hlim : Tendsto (fun k ↦ (deriv G (X (σ k (idx k)) ω) * ξ ω - H s ω) ^ 2)
              atTop (𝓝 0) := by
            have h1 := ((((hG'_cont.comp hcont).tendsto s).comp hσ_lim).mul_const (ξ ω)
              |>.sub_const (H s ω)).pow 2
            simpa [hH_val] using h1
          exact hlim.congr fun k ↦ by
            rw [simpleHolding_of_mem_Ioc ((hσ_mo k).monotoneOn _) (hidx_lt k) (hidx_mem k)]
        · refine tendsto_const_nhds.congr fun k ↦ ?_
          rw [simpleHolding_of_notMem_Ioc ((hσ_mo k).monotoneOn _) (by rwa [hσ0, hσ_last])]
          have hH0 : H s ω = 0 := by dsimp [H]; exact ite_eq_right hs
          rw [hH0, sub_self, zero_pow two_ne_zero]
    have hdiff_ae (k : ℕ) : (fun ω ↦ simpleGains (σ k) (φ k + 1) (h k) W t ω - hW.itoIntegral H t ω)
        =ᵐ[P] hW.itoIntegral (simpleHolding (σ k) (φ k + 1) (h k) - H) t := by
      have hk_bi := brownianIntegrable_simpleHolding (hh_sm k) (hh_L2 k)
      filter_upwards [hW.itoIntegral_simpleHolding_indist hc ((hσ_mo k).monotoneOn _) (hh_sm k)
        (hh_L2 k), hW.itoIntegral_sub_indist hc hk_bi hH_bi] with ω h1 h2
      have h2t := h2 t; dsimp only [Pi.sub_apply] at h2t; rw [h2t, h1 t]
    have hIto_L2 : Tendsto (fun k ↦ eLpNorm
        (fun ω ↦ simpleGains (σ k) (φ k + 1) (h k) W t ω - hW.itoIntegral H t ω) 2 P)
        atTop (𝓝 0) :=
      MeasureTheory.tendsto_eLpNorm_two_zero_of_tendsto_integral_sq
        (fun k ↦ (hW.memLp_itoIntegral hc ((brownianIntegrable_simpleHolding (hh_sm k)
          (hh_L2 k)).sub hH_bi) t).ae_eq (hdiff_ae k).symm)
        (hL2_hold.congr fun k ↦ by
          rw [integral_congr_ae ((hdiff_ae k).mono fun _ h ↦ congrArg (· ^ 2) h),
            hW.integral_sq_itoIntegral hc ((brownianIntegrable_simpleHolding (hh_sm k)
              (hh_L2 k)).sub hH_bi) t]; rfl)
    obtain ⟨ψ, hψ, hIto_ae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) hIto_L2).exists_seq_tendsto_ae
    filter_upwards [hFollmer_ae, hIto_ae] with ω hF hI
    linarith [tendsto_nhds_unique (hF.comp hψ.tendsto_atTop) hI]

end SimpleItoPrivate

namespace ProbabilityTheory

/-- **One-dimensional `C²` Itô formula for a simple bounded predictable diffusion**:
if `X_s = X_0 + ∫_0^s μ_r dr + ∫_0^s σ_r dW_r` where `σ = simpleHolding τ n a` has uniformly
bounded holdings and `G : ℝ → ℝ` is `C²` with bounded first derivative, then `G(X_t) - G(X_0)`
equals the Itô drift and stochastic-integral expansion almost surely. -/
theorem ito_simple_sigma_of_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W X μ : ℝ≥0 → Ω → ℝ} {G : ℝ → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ} {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hτ0 : τ 0 = 0) (hτ : MonotoneOn τ (Iic n))
    (ha_sm : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) (ha_bdd : ∀ j < n, ∀ ω, |a j ω| ≤ K)
    (hμ_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μ s ω) (Ioc 0 T) nnvolume)
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hX_eq : X ≡ᵐ[P] fun s ω ↦ X 0 ω + (∫ r in Ioc 0 s, μ r ω ∂nnvolume) +
      hW.itoIntegral (simpleHolding τ n a) s ω)
    (hG : ContDiff ℝ 2 G) (hG'_bdd : ∀ x, |deriv G x| ≤ M) (t : ℝ≥0) :
    let σ := simpleHolding τ n a
    (fun ω ↦ G (X t ω) - G (X 0 ω)) =ᵐ[P] fun ω ↦
      (∫ s in Ioc 0 t, (deriv G (X s ω) * μ s ω +
        (1 / 2) * deriv (deriv G) (X s ω) * (σ s ω) ^ 2) ∂nnvolume) +
      hW.itoIntegral (fun s ω' ↦ if s ≤ t then deriv G (X s ω') * σ s ω' else 0) t ω := by
  classical
  intro σ
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hG'_cont : Continuous (deriv G) := hG.continuous_deriv (by norm_num)
  have hG''_cont : Continuous (deriv (deriv G)) := continuous_deriv_deriv_of_contDiff_two hG
  have ha_L2 (j : ℕ) (hj : j < n) : MemLp (a j) 2 P :=
    (memLp_const K).mono ((ha_sm j hj).mono (ℱ.le _)).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hK]; exact ha_bdd j hj ω)
  have hσ_bi : BrownianIntegrable ℱ P σ := brownianIntegrable_simpleHolding ha_sm ha_L2
  let ρ (j : ℕ) : ℝ≥0 := if j ≤ n then min (τ j) t else t
  let c (j : ℕ) (ω : Ω) : ℝ := if j < n ∧ τ j < t then a j ω else 0
  have hρ0 : ρ 0 = 0 := by simp [ρ, hτ0]
  have hρ_last : ρ (n + 1) = t := by dsimp [ρ]; rw [ite_eq_right (by omega)]
  have hρ_le (j : ℕ) : ρ j ≤ t := by dsimp [ρ]; split_ifs <;> simp
  have hρ_mo (j : ℕ) (hj : j ≤ n) : ρ j ≤ ρ (j + 1) := by
    dsimp [ρ]; rw [ite_eq_left hj]
    by_cases hjn : j < n
    · rw [ite_eq_left (Nat.succ_le_of_lt hjn)]
      exact min_le_min_right t (hτ hj (Nat.succ_le_of_lt hjn) (Nat.le_succ j))
    · rw [ite_eq_right (by omega)]; exact min_le_right _ _
  have hc_sm (j : ℕ) : StronglyMeasurable[ℱ (ρ j)] (c j) := by
    by_cases h : j < n ∧ τ j < t
    · have hρj : ρ j = τ j := by dsimp [ρ]; rw [ite_eq_left h.1.le, min_eq_left h.2.le]
      have hcj : c j = a j := by ext ω; dsimp [c]; exact ite_eq_left h
      rw [hρj, hcj]; exact ha_sm j h.1
    · have hcj : c j = 0 := by ext ω; dsimp [c]; exact ite_eq_right h
      rw [hcj]; exact stronglyMeasurable_const
  have hc_bdd (j : ℕ) (ω : Ω) : |c j ω| ≤ K := by
    dsimp [c]; split_ifs with h; exacts [ha_bdd j h.1 ω, by simpa using hK]
  have hσ_on (j : ℕ) (hj : j ≤ n) {s : ℝ≥0} (hs : s ∈ Ioc (ρ j) (ρ (j + 1))) (ω : Ω) :
      σ s ω = c j ω := by
    dsimp [ρ] at hs; rw [ite_eq_left hj] at hs
    by_cases hjn : j < n
    · rw [ite_eq_left (Nat.succ_le_of_lt hjn)] at hs
      have hjt : τ j < t := lt_of_not_ge fun hge ↦ not_lt_of_ge (by
        rw [min_eq_right hge]; exact min_le_right _ _) (hs.1.trans_le hs.2)
      have hsj : s ∈ Ioc (τ j) (τ (j + 1)) :=
        ⟨min_eq_left hjt.le ▸ hs.1, hs.2.trans (min_le_left _ _)⟩
      dsimp [σ, c]; rw [ite_eq_left ⟨hjn, hjt⟩, simpleHolding_of_mem_Ioc hτ hjn hsj]
    · have hje : j = n := le_antisymm hj (not_lt.mp hjn); subst hje
      rw [ite_eq_right (by omega)] at hs; dsimp [σ, c]; rw [ite_eq_right (by omega)]
      exact simpleHolding_of_notMem_Ioc hτ (fun h ↦ by
        rcases le_total (τ j) t with hjt | htj
        · exact not_lt_of_ge h.2 (min_eq_left hjt ▸ hs.1)
        · exact not_lt_of_ge hs.2 (min_eq_right htj ▸ hs.1)) ω
  have hgains_diff (j : ℕ) (hj : j ≤ n) {s : ℝ≥0} (hs : s ∈ Icc (ρ j) (ρ (j + 1))) (ω : Ω) :
      simpleGains τ n a W s ω - simpleGains τ n a W (ρ j) ω = c j ω * (W s ω - W (ρ j) ω) := by
    rw [simpleGains_def, simpleGains_def, ← Finset.sum_sub_distrib]
    dsimp [ρ] at hs ⊢; rw [ite_eq_left hj] at hs ⊢
    by_cases hjn : j < n
    · rw [ite_eq_left (Nat.succ_le_of_lt hjn)] at hs
      by_cases hjt : τ j < t
      · dsimp [c]; rw [ite_eq_left (show j < n ∧ τ j < t from ⟨hjn, hjt⟩)]
        rw [min_eq_left hjt.le] at hs ⊢
        rw [Finset.sum_eq_single j (fun m hm hne ↦ by
          rw [Finset.mem_range] at hm; rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hm1 := hτ (Nat.succ_le_of_lt hm) hjn.le hlt
            have hm0 := (hτ hm.le (Nat.succ_le_of_lt hm) (Nat.le_succ m)).trans hm1
            rw [min_eq_left (hm1.trans hs.1), min_eq_left (hm0.trans hs.1),
              min_eq_left hm1, min_eq_left hm0, sub_self]
          · have hjm := hτ (Nat.succ_le_of_lt hjn) hm.le hgt
            have hm0 := hτ hm.le (Nat.succ_le_of_lt hm) (Nat.le_succ m)
            have hs1 := hs.2.trans ((min_le_left _ _).trans hjm)
            have hj1 := (hτ hjn.le (Nat.succ_le_of_lt hjn) (Nat.le_succ j)).trans hjm
            rw [min_eq_right (hs1.trans hm0), min_eq_right hs1,
              min_eq_right (hj1.trans hm0), min_eq_right hj1]; ring)
          (fun hm ↦ absurd (Finset.mem_range.mpr hjn) hm)]
        rw [min_eq_right (hs.2.trans (min_le_left _ _)), min_eq_left hs.1,
          min_eq_right (hτ hjn.le (Nat.succ_le_of_lt hjn) (Nat.le_succ j)), min_self]; ring
      · have hge : t ≤ τ j := le_of_not_gt hjt
        have hse : s = t := le_antisymm (hs.2.trans (min_le_right _ _)) (min_eq_right hge ▸ hs.1)
        dsimp [c]; rw [ite_eq_right (fun h ↦ hjt h.2), min_eq_right hge, hse, zero_mul]
        exact Finset.sum_eq_zero fun _ _ ↦ sub_self _
    · have hje : j = n := le_antisymm hj (not_lt.mp hjn)
      rw [hje] at hs ⊢
      rw [ite_eq_right (by omega)] at hs
      dsimp [c]; rw [ite_eq_right (by omega), zero_mul]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      have hmin_eq {x : ℝ≥0} (hx : x ≤ τ n) : min x s = min x (min (τ n) t) := by
        rcases le_total (τ n) t with hnt | htn
        · rw [min_eq_left hnt] at hs ⊢; rw [min_eq_left (hx.trans hs.1), min_eq_left hx]
        · rw [min_eq_right htn] at hs ⊢; rw [le_antisymm hs.2 hs.1]
      have hm1 := hτ (Nat.succ_le_of_lt hm) (mem_Iic.mpr le_rfl) (Nat.succ_le_of_lt hm)
      rw [hmin_eq hm1, hmin_eq ((hτ hm.le (Nat.succ_le_of_lt hm) (Nat.le_succ m)).trans hm1),
        sub_self]
  have hσ0 (ω : Ω) : σ 0 ω = 0 :=
    simpleHolding_of_notMem_Ioc hτ (t := 0) (fun h ↦ not_lt_of_ge zero_le h.1) ω
  have hσ_sq_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (σ s ω) ^ 2) (Ioc 0 t) nnvolume :=
    (hσ_bi.memLp_timeMeasure t).integrable_sq.prod_left_ae.mono fun ω hω ↦ by
      rw [IntegrableOn]; simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry] using hω
  have hprefix : ∀ k ≤ n + 1,
      (fun ω ↦ G (X (ρ k) ω) - G (X 0 ω)) =ᵐ[P] fun ω ↦
        (∫ s in Ioc 0 (ρ k), (deriv G (X s ω) * μ s ω +
          (1 / 2) * deriv (deriv G) (X s ω) * (σ s ω) ^ 2) ∂nnvolume) +
        hW.itoIntegral (fun s ω' ↦ if s ≤ ρ k then deriv G (X s ω') * σ s ω' else 0) t ω := by
    intro k hk; induction k with
    | zero =>
      filter_upwards [hW.itoIntegral_zero_indist hc] with ω h0
      have h0t : hW.itoIntegral 0 t ω = 0 := h0 t
      simp only [hρ0, sub_self, Ioc_self, Measure.restrict_empty, integral_zero_measure, zero_add]
      convert h0t.symm using 2; ext s ω'; simp only [Pi.zero_apply, nonpos_iff_eq_zero]
      by_cases hs : s = 0
      · rw [ite_eq_left hs, hs, hσ0, mul_zero]
      · rw [ite_eq_right hs]
    | succ m ih =>
      have hm : m ≤ n := by omega
      have hstep := ito_single_interval_drift hW hc (hρ_mo m hm) (hρ_le (m + 1)) hK hM
        hX_pred hX_cont hμ_int (hc_sm m) (hc_bdd m)
        (by
          filter_upwards [hX_eq, hμ_int,
            hW.itoIntegral_simpleHolding_indist hc hτ ha_sm ha_L2] with ω hXω hμω hgω s hs
          have hsplit : ∫ r in Ioc 0 s, μ r ω ∂nnvolume =
              (∫ r in Ioc 0 (ρ m), μ r ω ∂nnvolume) + ∫ r in Ioc (ρ m) s, μ r ω ∂nnvolume := by
            rw [← Ioc_union_Ioc_eq_Ioc zero_le hs.1]
            exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              ((hμω s).mono_set (Ioc_subset_Ioc_right hs.1))
              ((hμω s).mono_set (Ioc_subset_Ioc_left zero_le))
          rw [hXω s, hXω (ρ m), hsplit, hgω s, hgω (ρ m), ← hgains_diff m hm hs ω]; ring)
        hG hG'_bdd
      have hbi1 := brownianIntegrable_ite_le_mul hM hG'_cont hG'_bdd hX_pred hσ_bi (ρ m)
      have hbi2 := brownianIntegrable_Ioc_mul (P := P) (u := ρ m) (v := ρ (m + 1)) hK hM
        hG'_cont hG'_bdd hX_pred (hc_sm m) (hc_bdd m)
      have hadd_fn : (fun s ω ↦ if s ≤ ρ m then deriv G (X s ω) * σ s ω else 0) +
          (fun s ω ↦ if s ∈ Ioc (ρ m) (ρ (m + 1)) then deriv G (X s ω) * c m ω else 0) =
          fun s ω ↦ if s ≤ ρ (m + 1) then deriv G (X s ω) * σ s ω else 0 := by
        ext s ω; simp only [Pi.add_apply]
        by_cases h1 : s ≤ ρ m
        · rw [ite_eq_left h1, ite_eq_right (fun h ↦ not_lt_of_ge h1 h.1), add_zero,
            ite_eq_left (h1.trans (hρ_mo m hm))]
        · by_cases h2 : s ≤ ρ (m + 1)
          · have hmem : s ∈ Ioc (ρ m) (ρ (m + 1)) := ⟨lt_of_not_ge h1, h2⟩
            rw [ite_eq_right h1, ite_eq_left hmem, zero_add, ite_eq_left h2, hσ_on m hm hmem]
          · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h2 h.2), add_zero, ite_eq_right h2]
      filter_upwards [ih (by omega), hstep, hW.itoIntegral_add_indist hc hbi1 hbi2,
        hX_cont, hμ_int, hσ_sq_int] with ω hih hst hadd hcont hμω hσsqω
      have haddt := hadd t
      have hI_eq : ∫ s in Ioc (ρ m) (ρ (m + 1)), (deriv G (X s ω) * μ s ω +
            (1 / 2) * deriv (deriv G) (X s ω) * c m ω ^ 2) ∂nnvolume =
          ∫ s in Ioc (ρ m) (ρ (m + 1)), (deriv G (X s ω) * μ s ω +
            (1 / 2) * deriv (deriv G) (X s ω) * σ s ω ^ 2) ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hσ_on m hm hs ω]
      have hint_all : IntegrableOn (fun s ↦ deriv G (X s ω) * μ s ω +
          (1 / 2) * deriv (deriv G) (X s ω) * σ s ω ^ 2) (Ioc 0 t) nnvolume := by
        refine (((hμω t).norm.const_mul M).mono'
          ((hG'_cont.comp hcont).aestronglyMeasurable.mul (hμω t).aestronglyMeasurable)
          (.of_forall fun s ↦ by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hG'_bdd _) (abs_nonneg _))).add ?_
        obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (continuous_const.mul (hG''_cont.comp hcont)).continuousOn
        refine (hσsqω.const_mul (max C₂ 0)).mono'
          ((continuous_const.mul (hG''_cont.comp hcont)).aestronglyMeasurable.mul
            hσsqω.aestronglyMeasurable)
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
            have hC₂s : |(1 / 2 : ℝ) * deriv (deriv G) (X s ω)| ≤ C₂ := by
              simpa only [Real.norm_eq_abs, Pi.mul_apply, Function.comp_apply] using
                hC₂ s ⟨hs.1.le, hs.2⟩
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (σ s ω))]
            exact mul_le_mul_of_nonneg_right (hC₂s.trans (le_max_left _ _)) (sq_nonneg _))
      have hunion : (∫ s in Ioc 0 (ρ m), (deriv G (X s ω) * μ s ω +
              (1 / 2) * deriv (deriv G) (X s ω) * σ s ω ^ 2) ∂nnvolume) +
            (∫ s in Ioc (ρ m) (ρ (m + 1)), (deriv G (X s ω) * μ s ω +
              (1 / 2) * deriv (deriv G) (X s ω) * σ s ω ^ 2) ∂nnvolume) =
          ∫ s in Ioc 0 (ρ (m + 1)), (deriv G (X s ω) * μ s ω +
            (1 / 2) * deriv (deriv G) (X s ω) * σ s ω ^ 2) ∂nnvolume := by
        rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint_all.mono_set (Ioc_subset_Ioc_right (hρ_le m)))
          (hint_all.mono_set (Ioc_subset_Ioc zero_le (hρ_le (m + 1)))),
          Ioc_union_Ioc_eq_Ioc zero_le (hρ_mo m hm)]
      rw [hadd_fn] at haddt; dsimp only [Pi.add_apply] at haddt
      rw [hI_eq] at hst; linarith
  simpa only [hρ_last] using hprefix (n + 1) le_rfl

end ProbabilityTheory

end
end
