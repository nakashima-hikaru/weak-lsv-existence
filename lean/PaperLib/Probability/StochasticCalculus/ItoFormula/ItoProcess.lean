module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Process.StochasticInterval

/-!
# One-Dimensional Brownian Itô Processes and the `C²` Itô Formula

This module completes the one-dimensional `C²` Itô formula on open domains `U ⊆ ℝ` for continuous
Brownian Itô processes (`ProbabilityTheory.IsItoProcess`, publicly re-exported from
`PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic`), together with
domain-authentic `[Nontrivial]` witnesses on Wiener space.

## Main declarations

* `ProbabilityTheory.IsItoProcess.comp_contDiffOn_indist`,
  `ProbabilityTheory.IsItoProcess.comp_contDiffOn`,
  `ProbabilityTheory.IsItoProcess.comp_contDiff`,
  `ProbabilityTheory.IsItoProcess.stoppedProcess_comp_contDiffOn`.
* `ProbabilityTheory.exists_isItoProcess_brownian_sq`,
  `ProbabilityTheory.exists_not_isItoProcess_wrong_drift`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. General `L²`, local, and open-domain `C²` Itô-formula reductions -/

section ItoFormulaPrivate

private lemma continuous_deriv_deriv_of_contDiff_two {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) :
    Continuous (deriv (deriv G)) := (hG.deriv' (n := 1)).continuous_deriv_one

private lemma ae_integrableOn_of_locallyBounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {g μ : ℝ≥0 → Ω → ℝ}
    (hg_pred : IsStronglyPredictable ℱ g) (hμ_pred : IsStronglyPredictable ℱ μ)
    (hg_bdd : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |g s ω| ≤ C)
    (hμ_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μ s ω) (Ioc 0 T) nnvolume) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ g s ω * μ s ω) (Ioc 0 T) nnvolume := by
  filter_upwards [hg_bdd, hμ_int] with ω hgb hμi T
  obtain ⟨C, hC⟩ := hgb T
  refine ((hμi T).norm.const_mul (max C 0)).mono'
    ((((hg_pred.mul hμ_pred).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left _ _)) (abs_nonneg _))

private lemma locallyBrownianIntegrable_mul_of_ae_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {g σ : ℝ≥0 → Ω → ℝ}
    (hg_pred : IsStronglyPredictable ℱ g)
    (hg_bdd : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |g s ω| ≤ C)
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ g t ω * σ t ω) := by
  refine ⟨hg_pred.mul hσ.isStronglyPredictable, ?_⟩
  filter_upwards [hg_bdd, hσ.ae_memLp] with ω hgb hm T
  obtain ⟨C, hC⟩ := hgb T
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hm' : MemLp (fun s ↦ σ s ω) 2 (nnvolume.restrict (Ioc 0 T)) := by
    simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hm T
  refine (hm'.const_mul (max C 0)).mono
    ((((hg_pred.mul hσ.isStronglyPredictable).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right C 0)]
      exact mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left _ _)) (abs_nonneg _))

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

private lemma integral_sq_eq_eLpNorm_toReal_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    ∫ x, (f x) ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μ) (p := 2) (f := f)
    (OfNat.ofNat_ne_zero 2) ENNReal.ofNat_ne_top hf.aestronglyMeasurable
  have h2 : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, (f x) ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun x ↦ by
      rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
  have h3 : (eLpNorm f 2 μ).toReal = (∫ x, (f x) ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    rw [h1, ENNReal.toReal_ofNat, h2, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [h3, ← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _),
    one_div_mul_cancel two_ne_zero, Real.rpow_one]

private lemma exists_subseq_sq_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {hm : ℕ → ℝ≥0 → Ω → ℝ} {h : ℝ≥0 → Ω → ℝ} (t : ℝ≥0)
    (hhm : ∀ m, BrownianIntegrable ℱ P (hm m)) (hh : BrownianIntegrable ℱ P h)
    (hL2 : Tendsto (fun m ↦ eLpNorm
      (Function.uncurry (hm m) - Function.uncurry h) 2 ((timeMeasure t).prod P)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun m ω ↦ ∫ s in Ioc 0 t, (hm m s ω - h s ω) ^ 2 ∂nnvolume) atTop 0 := by
  have hsq : Tendsto (fun m ↦ ENNReal.ofReal (∫ p, (hm m p.1 p.2 - h p.1 p.2) ^ 2
      ∂((timeMeasure t).prod P))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m ↦ (eLpNorm (Function.uncurry (hm m) - Function.uncurry h) 2
        ((timeMeasure t).prod P)).toReal ^ 2) atTop (𝓝 0) := by
      simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL2).pow 2
    have h1 : Tendsto (fun m ↦ ∫ p, (hm m p.1 p.2 - h p.1 p.2) ^ 2 ∂((timeMeasure t).prod P))
        atTop (𝓝 0) := h0.congr fun m ↦
      (integral_sq_eq_eLpNorm_toReal_sq (((hhm m).memLp_timeMeasure t).sub
        (hh.memLp_timeMeasure t))).symm
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h1
  have hL1 : Tendsto (fun m ↦ eLpNorm
      (fun ω ↦ ∫ s in Ioc 0 t, (hm m s ω - h s ω) ^ 2 ∂nnvolume) 1 P) atTop (𝓝 0) := by
    refine hsq.congr fun m ↦ ?_
    have hd := ((hhm m).memLp_timeMeasure t).sub (hh.memLp_timeMeasure t)
    have hQ_aem :
        AEStronglyMeasurable (fun ω ↦ ∫ s in Ioc 0 t, (hm m s ω - h s ω) ^ 2 ∂nnvolume) P :=
      hd.integrable_sq.integral_prod_right.aestronglyMeasurable.congr (.of_forall fun ω ↦ by
        rw [timeMeasure_def, nnvolume_def]; rfl)
    rw [eLpNorm_one_eq_lintegral_eNorm hQ_aem]
    change ENNReal.ofReal (∫ p, (Function.uncurry (hm m) - Function.uncurry h) p ^ 2
      ∂((timeMeasure t).prod P)) = _
    rw [ofReal_integral_eq_lintegral_ofReal hd.integrable_sq (.of_forall fun _ ↦ sq_nonneg _),
      lintegral_prod_symm (f := fun p ↦ ENNReal.ofReal ((Function.uncurry (hm m) -
        Function.uncurry h) p ^ 2))
        (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hd.integrable_sq.aemeasurable)]
    refine lintegral_congr_ae (hd.integrable_sq.prod_left_ae.mono fun ω hω ↦ ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal (integral_nonneg fun _ ↦ sq_nonneg _), timeMeasure_def, ← nnvolume_def,
      ofReal_integral_eq_lintegral_ofReal (by
        simpa only [timeMeasure_def, ← nnvolume_def, Pi.sub_apply, Function.uncurry] using hω)
        (.of_forall fun _ ↦ sq_nonneg _)]
    rfl
  exact tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (by simpa using hL1)

private lemma tendstoInMeasure_sSup_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σm : ℕ → ℝ≥0 → Ω → ℝ} {σ : ℝ≥0 → Ω → ℝ} (t : ℝ≥0)
    (hσm : ∀ m, BrownianIntegrable ℱ P (σm m)) (hσ : BrownianIntegrable ℱ P σ)
    (hL2 : Tendsto (fun m ↦ eLpNorm
      (Function.uncurry (σm m) - Function.uncurry σ) 2 ((timeMeasure t).prod P)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun m ω ↦ sSup ((fun s ↦
      |hW.itoIntegral (σm m) s ω - hW.itoIntegral σ s ω|) '' Icc 0 t)) atTop 0 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let S (m : ℕ) (ω : Ω) : ℝ :=
    sSup ((fun s ↦ |hW.itoIntegral (σm m) s ω - hW.itoIntegral σ s ω|) '' Icc 0 t)
  have hS_lp (m : ℕ) : MemLp (S m) 2 P ∧
      ∫ ω, (S m ω) ^ 2 ∂P ≤ 4 * ∫ p, (σm m p.1 p.2 - σ p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
    have heq_m : S m =ᵐ[P] fun ω ↦ sSup ((fun s ↦ |hW.itoIntegral (σm m - σ) s ω|) '' Icc 0 t) :=
      (hW.itoIntegral_sub_indist hc (hσm m) hσ).mono fun ω hω ↦ by
        dsimp [S]; congr 1; ext y; simp only [mem_image]
        exact ⟨fun ⟨s, hs, hy⟩ ↦ ⟨s, hs, by simpa [hω s] using hy⟩,
          fun ⟨s, hs, hy⟩ ↦ ⟨s, hs, by simpa [hω s] using hy⟩⟩
    refine ⟨(hW.memLp_sSup_abs_itoIntegral hc ((hσm m).sub hσ) t).ae_eq heq_m.symm, ?_⟩
    rw [integral_congr_ae (heq_m.mono fun _ h ↦ congrArg (· ^ 2) h)]
    exact hW.integral_sq_sSup_abs_itoIntegral_le hc ((hσm m).sub hσ) t
  have hsq : Tendsto (fun m ↦ ∫ p, (σm m p.1 p.2 - σ p.1 p.2) ^ 2 ∂((timeMeasure t).prod P))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun m ↦ (eLpNorm (Function.uncurry (σm m) - Function.uncurry σ) 2
        ((timeMeasure t).prod P)).toReal ^ 2) atTop (𝓝 0) := by
      simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL2).pow 2
    exact h0.congr fun m ↦ (integral_sq_eq_eLpNorm_toReal_sq
      (((hσm m).memLp_timeMeasure t).sub (hσ.memLp_timeMeasure t))).symm
  exact tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) (by
    simpa using MeasureTheory.tendsto_eLpNorm_two_zero_of_tendsto_integral_sq (fun m ↦ (hS_lp m).1)
      (squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun m ↦ (hS_lp m).2)
        (by simpa using hsq.const_mul 4)))

private lemma tendsto_integral_mul_sq_sub_sq {t : ℝ≥0} {g f : ℕ → ℝ≥0 → ℝ} {f0 : ℝ≥0 → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ k s, |g k s| ≤ M)
    (hg_m : ∀ k, AEStronglyMeasurable (g k) (nnvolume.restrict (Ioc 0 t)))
    (hf0_sq : IntegrableOn (fun s ↦ (f0 s) ^ 2) (Ioc 0 t) nnvolume)
    (hfk_sq : ∀ k, IntegrableOn (fun s ↦ (f k s) ^ 2) (Ioc 0 t) nnvolume)
    (hdiff_sq : ∀ k, IntegrableOn (fun s ↦ (f k s - f0 s) ^ 2) (Ioc 0 t) nnvolume)
    (hQ : Tendsto (fun k ↦ ∫ s in Ioc 0 t, (f k s - f0 s) ^ 2 ∂nnvolume) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ s in Ioc 0 t, g k s * ((f k s) ^ 2 - (f0 s) ^ 2) ∂nnvolume)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let I0 : ℝ := ∫ s in Ioc 0 t, (f0 s) ^ 2 ∂nnvolume
  have hI0 : 0 ≤ I0 := integral_nonneg fun _ ↦ sq_nonneg _
  let η : ℝ := ε / (2 * (M + 1) * (I0 + 1))
  have hη : 0 < η := by positivity
  let Cη : ℝ := (M + 1) * (1 + 1 / η)
  have hCη : 0 < Cη := by positivity
  filter_upwards [hQ.eventually (Iio_mem_nhds (div_pos (half_pos hε) hCη))] with k hk
  rw [Real.dist_eq, sub_zero]
  have hpt (s : ℝ≥0) : |g k s * ((f k s) ^ 2 - (f0 s) ^ 2)| ≤
      Cη * (f k s - f0 s) ^ 2 + M * η * (f0 s) ^ 2 := by
    have hsq : |(f k s) ^ 2 - (f0 s) ^ 2| ≤ (1 + 1 / η) * (f k s - f0 s) ^ 2 + η * (f0 s) ^ 2 := by
      rw [show (f k s) ^ 2 - (f0 s) ^ 2 = (f k s - f0 s) ^ 2 + 2 * f0 s * (f k s - f0 s) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h0 : 0 ≤ (|f k s - f0 s| - η * |f0 s|) ^ 2 := sq_nonneg _
      have h1 : (1 / η) * |f k s - f0 s| ^ 2 * η = |f k s - f0 s| ^ 2 := by field_simp
      rw [← sq_abs (f k s - f0 s), ← sq_abs (f0 s)]
      nlinarith
    calc |g k s * ((f k s) ^ 2 - (f0 s) ^ 2)|
        = |g k s| * |(f k s) ^ 2 - (f0 s) ^ 2| := abs_mul _ _
      _ ≤ M * ((1 + 1 / η) * (f k s - f0 s) ^ 2 + η * (f0 s) ^ 2) :=
          mul_le_mul (hg_bdd k s) hsq (abs_nonneg _) hM
      _ ≤ Cη * (f k s - f0 s) ^ 2 + M * η * (f0 s) ^ 2 := by
          dsimp [Cη]; nlinarith [sq_nonneg (f k s - f0 s), one_div_pos.mpr hη]
  have hint_l : IntegrableOn (fun s ↦ g k s * ((f k s) ^ 2 - (f0 s) ^ 2)) (Ioc 0 t) nnvolume :=
    (((hfk_sq k).sub hf0_sq).norm.const_mul M).mono'
      ((hg_m k).mul ((hfk_sq k).sub hf0_sq).aestronglyMeasurable)
      (.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hg_bdd k s) (abs_nonneg _))
  have hnorm_le : |∫ s in Ioc 0 t, g k s * ((f k s) ^ 2 - (f0 s) ^ 2) ∂nnvolume| ≤
      ∫ s in Ioc 0 t, |g k s * ((f k s) ^ 2 - (f0 s) ^ 2)| ∂nnvolume := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun s ↦ g k s * ((f k s) ^ 2 - (f0 s) ^ 2))
  calc |∫ s in Ioc 0 t, g k s * ((f k s) ^ 2 - (f0 s) ^ 2) ∂nnvolume|
      ≤ ∫ s in Ioc 0 t, (Cη * (f k s - f0 s) ^ 2 + M * η * (f0 s) ^ 2) ∂nnvolume :=
        hnorm_le.trans <| integral_mono (hint_l.norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _))
          (((hdiff_sq k).const_mul Cη).add (hf0_sq.const_mul _)) hpt
    _ = Cη * (∫ s in Ioc 0 t, (f k s - f0 s) ^ 2 ∂nnvolume) + M * η * I0 := by
        rw [integral_add ((hdiff_sq k).const_mul Cη) (hf0_sq.const_mul _), integral_const_mul,
          integral_const_mul]
    _ < ε / 2 + ε / 2 := by
        have ht1 : Cη * (∫ s in Ioc 0 t, (f k s - f0 s) ^ 2 ∂nnvolume) < ε / 2 := by
          rwa [← lt_div_iff₀' hCη]
        have ht2 : M * η * I0 < ε / 2 := by
          dsimp [η]; have hden : 0 < (M + 1) * (I0 + 1) := by positivity
          have hfrac : M * I0 / ((M + 1) * (I0 + 1)) < 1 := by rw [div_lt_one hden]; nlinarith
          have heq : M * (ε / (2 * (M + 1) * (I0 + 1))) * I0 =
              (ε / 2) * (M * I0 / ((M + 1) * (I0 + 1))) := by
            have : (M + 1) * (I0 + 1) ≠ 0 := hden.ne'
            field_simp
          rw [heq]; nlinarith
        linarith
    _ = ε := add_halves ε

private lemma ito_brownianIntegrable_of_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W X μ σ : ℝ≥0 → Ω → ℝ} {G : ℝ → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {M : ℝ} (hM : 0 ≤ M)
    (hμ_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μ s ω) (Ioc 0 T) nnvolume)
    (hσ_bi : BrownianIntegrable ℱ P σ)
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hX_eq : X ≡ᵐ[P] fun s ω ↦ X 0 ω + (∫ r in Ioc 0 s, μ r ω ∂nnvolume) + hW.itoIntegral σ s ω)
    (hG : ContDiff ℝ 2 G) (hG'_bdd : ∀ x, |deriv G x| ≤ M)
    (hG''_bdd : ∀ x, |deriv (deriv G) x| ≤ M) (t : ℝ≥0) :
    (fun ω ↦ G (X t ω) - G (X 0 ω)) =ᵐ[P] fun ω ↦
      (∫ s in Ioc 0 t, (deriv G (X s ω) * μ s ω +
        (1 / 2) * deriv (deriv G) (X s ω) * (σ s ω) ^ 2) ∂nnvolume) +
      hW.itoIntegral (fun s ω' ↦ if s ≤ t then deriv G (X s ω') * σ s ω' else 0) t ω := by
  classical
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hG'_cont : Continuous (deriv G) := hG.continuous_deriv (by norm_num)
  have hG''_cont : Continuous (deriv (deriv G)) := continuous_deriv_deriv_of_contDiff_two hG
  obtain ⟨nm, τm, am, Cm, hτm0, hτm_st, ham_sm, ham_bd, hσm_err⟩ :=
    hσ_bi.exists_seq_simpleHolding_tendsto_eLpNorm
  let σm (m : ℕ) : ℝ≥0 → Ω → ℝ := simpleHolding (τm m) (nm m) (am m)
  have hσm_bi (m : ℕ) : BrownianIntegrable ℱ P (σm m) :=
    brownianIntegrable_simpleHolding (ham_sm m) fun j hj ↦
      (memLp_const (max (Cm m) 0)).mono ((ham_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right (Cm m) 0)]
          exact (ham_bd m j hj ω).trans (le_max_left _ _))
  have hσm_L2 : Tendsto (fun m ↦ eLpNorm (Function.uncurry (σm m) - Function.uncurry σ) 2
      ((timeMeasure t).prod P)) atTop (𝓝 0) := hσm_err t
  obtain ⟨φ₁, hφ₁, hS_ae⟩ :=
    (tendstoInMeasure_sSup_itoIntegral hW hc t hσm_bi hσ_bi hσm_L2).exists_seq_tendsto_ae
  obtain ⟨φ₂, hφ₂, hQσ_ae⟩ := ((exists_subseq_sq_tendsto t hσm_bi hσ_bi hσm_L2).comp
    hφ₁.tendsto_atTop).exists_seq_tendsto_ae
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ : StrictMono ψ := hφ₁.comp hφ₂
  let Xk (k : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
    X s ω + hW.itoIntegral (σm (ψ k)) s ω - hW.itoIntegral σ s ω
  have hXk_pred (k : ℕ) : IsStronglyPredictable ℱ (Xk k) :=
    (hX_pred.add (hW.isStronglyPredictable_itoIntegral hc (hσm_bi (ψ k)))).sub
      (hW.isStronglyPredictable_itoIntegral hc hσ_bi)
  have hXk_cont (k : ℕ) : ∀ᵐ ω ∂P, Continuous (fun s ↦ Xk k s ω) := by
    filter_upwards [hX_cont, hW.ae_continuous_itoIntegral hc (hσm_bi (ψ k)),
      hW.ae_continuous_itoIntegral hc hσ_bi] with ω cX c1 c2
    exact (cX.add c1).sub c2
  have hito_k (k : ℕ) := ito_simple_sigma_of_bdd hW hc (le_max_right (Cm (ψ k)) 0) hM
    (hτm0 (ψ k)) (hτm_st (ψ k)).monotoneOn (ham_sm (ψ k))
    (fun j hj ω ↦ (ham_bd (ψ k) j hj ω).trans (le_max_left _ _))
    hμ_int (hXk_pred k) (hXk_cont k)
    (by
      filter_upwards [hX_eq, hW.itoIntegral_zero_ae_eq hc (hσm_bi (ψ k)),
        hW.itoIntegral_zero_ae_eq hc hσ_bi] with ω hXω h0m h0s s
      dsimp only [Xk]
      rw [hXω s, show hW.itoIntegral (σm (ψ k)) 0 ω = 0 from h0m,
        show hW.itoIntegral σ 0 ω = 0 from h0s]; ring)
    hG hG'_bdd t
  have hXk_unif : ∀ᵐ ω ∂P, ∀ s ∈ Icc 0 t, Tendsto (fun k ↦ Xk k s ω) atTop (𝓝 (X s ω)) := by
    filter_upwards [hS_ae, hW.ae_continuous_itoIntegral hc hσ_bi,
      ae_all_iff.mpr fun k ↦ hW.ae_continuous_itoIntegral hc (hσm_bi (ψ k))] with ω hS cσ cσm s hs
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (by simpa using hS.comp hφ₂.tendsto_atTop))
    rw [Real.norm_eq_abs, show Xk k s ω - X s ω =
        hW.itoIntegral (σm (ψ k)) s ω - hW.itoIntegral σ s ω by dsimp [Xk]; ring]
    exact le_csSup ((isCompact_Icc.image ((cσm k).sub cσ).abs).bddAbove) ⟨s, hs, rfl⟩
  let H_lim : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ t then deriv G (X s ω) * σ s ω else 0
  let H_k (k : ℕ) : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ t then deriv G (Xk k s ω) * σm (ψ k) s ω else 0
  have hH_bi : BrownianIntegrable ℱ P H_lim :=
    brownianIntegrable_ite_le_mul hM hG'_cont hG'_bdd hX_pred hσ_bi t
  have hHk_bi (k : ℕ) : BrownianIntegrable ℱ P (H_k k) :=
    brownianIntegrable_ite_le_mul hM hG'_cont hG'_bdd (hXk_pred k) (hσm_bi (ψ k)) t
  have hIto_L2 : Tendsto (fun k ↦ eLpNorm (hW.itoIntegral (H_k k) t - hW.itoIntegral H_lim t) 2 P)
      atTop (𝓝 0) := by
    have hdom2 (k : ℕ) (p : ℝ≥0 × Ω) :
        ‖2 * (deriv G (Xk k p.1 p.2) - deriv G (X p.1 p.2)) ^ 2 * (σ p.1 p.2) ^ 2‖ ≤
          8 * M ^ 2 * (σ p.1 p.2) ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hd : |deriv G (Xk k p.1 p.2) - deriv G (X p.1 p.2)| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hG'_bdd (Xk k p.1 p.2), hG'_bdd (X p.1 p.2)])
      have hsq : (deriv G (Xk k p.1 p.2) - deriv G (X p.1 p.2)) ^ 2 ≤ 4 * M ^ 2 := by
        nlinarith [sq_abs (deriv G (Xk k p.1 p.2) - deriv G (X p.1 p.2)),
          abs_nonneg (deriv G (Xk k p.1 p.2) - deriv G (X p.1 p.2))]
      nlinarith [sq_nonneg (σ p.1 p.2)]
    have haes2 (k : ℕ) : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦
        2 * (deriv G (Xk k p.1 p.2) - deriv G (X p.1 p.2)) ^ 2 * (σ p.1 p.2) ^ 2)
        ((timeMeasure t).prod P) :=
      ((((((hG'_cont.comp_stronglyMeasurable (hXk_pred k)).sub
        (hG'_cont.comp_stronglyMeasurable hX_pred)).mono
          ℱ.predictable_le_prod).aestronglyMeasurable.pow
        2).const_mul 2).mul
        ((hσ_bi.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable.pow 2))
    have hprod_lim : Tendsto (fun k ↦ ∫ p, (H_k k p.1 p.2 - H_lim p.1 p.2) ^ 2
        ∂((timeMeasure t).prod P)) atTop (𝓝 0) := by
      have hterm1 : Tendsto (fun k ↦ ∫ p, 2 * M ^ 2 * (σm (ψ k) p.1 p.2 - σ p.1 p.2) ^ 2
          ∂((timeMeasure t).prod P)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun k ↦ (eLpNorm (Function.uncurry (σm (ψ k)) - Function.uncurry σ) 2
            ((timeMeasure t).prod P)).toReal ^ 2) atTop (𝓝 0) := by
          simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
            (hσm_L2.comp hψ.tendsto_atTop)).pow 2
        have h1 : Tendsto (fun k ↦ ∫ p, (σm (ψ k) p.1 p.2 - σ p.1 p.2) ^ 2
            ∂((timeMeasure t).prod P)) atTop (𝓝 0) := h0.congr fun k ↦
          (integral_sq_eq_eLpNorm_toReal_sq (((hσm_bi (ψ k)).memLp_timeMeasure t).sub
            (hσ_bi.memLp_timeMeasure t))).symm
        simpa only [mul_zero, integral_const_mul] using h1.const_mul (2 * M ^ 2)
      have hterm2 : Tendsto (fun k ↦ ∫ p, 2 * (deriv G (Xk k p.1 p.2) - deriv G (X p.1 p.2)) ^ 2 *
          (σ p.1 p.2) ^ 2 ∂((timeMeasure t).prod P)) atTop (𝓝 0) := by
        have h0 : (∫ _ : ℝ≥0 × Ω, (0 : ℝ) ∂((timeMeasure t).prod P)) = 0 := integral_zero _ _
        rw [← h0]
        refine tendsto_integral_of_dominated_convergence
          (fun p : ℝ≥0 × Ω ↦ 8 * M ^ 2 * (σ p.1 p.2) ^ 2) haes2
          ((hσ_bi.memLp_timeMeasure t).integrable_sq.const_mul (8 * M ^ 2))
          (fun k ↦ .of_forall (hdom2 k)) ?_
        have hmem : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure t).prod P), p.1 ∈ Ioc 0 t := by
          rw [timeMeasure_def, ← nnvolume_def]
          exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae hXk_unif, hmem] with ⟨s, ω⟩ hXω hs
        have hlim := (((((hG'_cont.tendsto (X s ω)).comp (hXω s ⟨zero_le, hs.2⟩)).sub_const
          (deriv G (X s ω))).pow 2).const_mul 2).mul_const ((σ s ω) ^ 2)
        simpa using hlim
      refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (by simpa using hterm1.add hterm2)
      have hi1 : Integrable (fun p : ℝ≥0 × Ω ↦ 2 * M ^ 2 * (σm (ψ k) p.1 p.2 - σ p.1 p.2) ^ 2)
          ((timeMeasure t).prod P) :=
        (((hσm_bi (ψ k)).memLp_timeMeasure t).sub
          (hσ_bi.memLp_timeMeasure t)).integrable_sq.const_mul _
      have hi2 : Integrable (fun p : ℝ≥0 × Ω ↦ 2 * (deriv G (Xk k p.1 p.2) -
          deriv G (X p.1 p.2)) ^ 2 * (σ p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
        ((hσ_bi.memLp_timeMeasure t).integrable_sq.const_mul (8 * M ^ 2)).mono' (haes2 k)
          (.of_forall (hdom2 k))
      rw [← integral_add hi1 hi2]
      refine integral_mono (((hHk_bi k).memLp_timeMeasure t).sub
        (hH_bi.memLp_timeMeasure t)).integrable_sq (hi1.add hi2) fun ⟨s, ω⟩ ↦ ?_
      dsimp only [H_k, H_lim]; split_ifs
      · have hsq_g : deriv G (Xk k s ω) ^ 2 ≤ M ^ 2 := by
          nlinarith [sq_abs (deriv G (Xk k s ω)), abs_nonneg (deriv G (Xk k s ω)),
            hG'_bdd (Xk k s ω)]
        have hsplit : deriv G (Xk k s ω) * σm (ψ k) s ω - deriv G (X s ω) * σ s ω =
            deriv G (Xk k s ω) * (σm (ψ k) s ω - σ s ω) +
              (deriv G (Xk k s ω) - deriv G (X s ω)) * σ s ω := by ring
        rw [hsplit]
        nlinarith [sq_nonneg (deriv G (Xk k s ω) * (σm (ψ k) s ω - σ s ω) -
          (deriv G (Xk k s ω) - deriv G (X s ω)) * σ s ω), sq_nonneg (σm (ψ k) s ω - σ s ω)]
      · rw [sub_self, zero_pow two_ne_zero]; positivity
    refine MeasureTheory.tendsto_eLpNorm_two_zero_of_tendsto_integral_sq
      (fun k ↦ (hW.memLp_itoIntegral hc (hHk_bi k) t).sub (hW.memLp_itoIntegral hc hH_bi t)) ?_
    refine hprod_lim.congr fun k ↦ ?_
    change ∫ p, ((H_k k - H_lim) p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) = _
    rw [← hW.integral_sq_itoIntegral hc ((hHk_bi k).sub hH_bi) t]
    exact integral_congr_ae <| (hW.itoIntegral_sub_indist hc (hHk_bi k) hH_bi).mono fun ω h ↦ by
      dsimp only [Pi.sub_apply]; rw [h t]; rfl
  obtain ⟨χ, hχ, hI_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) hIto_L2).exists_seq_tendsto_ae
  have hσ_sq_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (σ s ω) ^ 2) (Ioc 0 t) nnvolume :=
    (hσ_bi.memLp_timeMeasure t).integrable_sq.prod_left_ae.mono fun ω hω ↦ by
      rw [IntegrableOn]; simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry] using hω
  have hσm_sq_int (m : ℕ) : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (σm m s ω) ^ 2) (Ioc 0 t) nnvolume :=
    ((hσm_bi m).memLp_timeMeasure t).integrable_sq.prod_left_ae.mono fun ω hω ↦ by
      rw [IntegrableOn]; simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry] using hω
  filter_upwards [hXk_unif, hQσ_ae, hI_ae, hμ_int, hσ_sq_int, ae_all_iff.mpr hσm_sq_int,
    ae_all_iff.mpr hito_k, ae_all_iff.mpr fun k ↦ hW.itoIntegral_zero_ae_eq hc (hσm_bi (ψ k)),
    hW.itoIntegral_zero_ae_eq hc hσ_bi] with ω hXω hQσω hIω hμω hσsqω hσmsqω hitoω h0m h0s
  have hLHS : Tendsto (fun k ↦ G (Xk (χ k) t ω) - G (Xk (χ k) 0 ω)) atTop
      (𝓝 (G (X t ω) - G (X 0 ω))) := by
    have h0 (k : ℕ) : Xk (χ k) 0 ω = X 0 ω := by
      dsimp [Xk]; rw [show hW.itoIntegral (σm (ψ (χ k))) 0 ω = 0 from h0m (χ k),
        show hW.itoIntegral σ 0 ω = 0 from h0s]; ring
    simp_rw [h0]
    exact ((hG.continuous.tendsto _).comp
      ((hXω t ⟨zero_le, le_rfl⟩).comp hχ.tendsto_atTop)).sub_const _
  have haes_g' (k : ℕ) : AEStronglyMeasurable (fun s ↦ deriv G (Xk (χ k) s ω))
      (nnvolume.restrict (Ioc 0 t)) :=
    (((hG'_cont.comp_stronglyMeasurable (hXk_pred (χ k))).mono
      ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have haes_g'' (k : ℕ) : AEStronglyMeasurable (fun s ↦ (1 / 2) * deriv (deriv G) (Xk (χ k) s ω))
      (nnvolume.restrict (Ioc 0 t)) :=
    ((((hG''_cont.comp_stronglyMeasurable (hXk_pred (χ k))).mono
      ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable).const_mul (1 / 2)
  have hIntA : Tendsto (fun k ↦ ∫ s in Ioc 0 t, (deriv G (Xk (χ k) s ω) * μ s ω +
        (1 / 2) * deriv (deriv G) (Xk (χ k) s ω) * (σ s ω) ^ 2) ∂nnvolume) atTop
      (𝓝 (∫ s in Ioc 0 t, (deriv G (X s ω) * μ s ω +
        (1 / 2) * deriv (deriv G) (X s ω) * (σ s ω) ^ 2) ∂nnvolume)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun s ↦ M * |μ s ω| + (1 / 2) * M * (σ s ω) ^ 2)
      (fun k ↦ ((haes_g' k).mul (hμω t).aestronglyMeasurable).add
        ((haes_g'' k).mul hσsqω.aestronglyMeasurable))
      (((hμω t).norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _)).const_mul M |>.add
        (hσsqω.const_mul ((1 / 2) * M)))
      (fun k ↦ .of_forall fun s ↦ by
        rw [Real.norm_eq_abs]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hG'_bdd _) (abs_nonneg _)
        · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg (sq_nonneg (σ s ω))]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hG''_bdd _) (by norm_num))
            (sq_nonneg _))
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
        (((hG'_cont.tendsto _).comp ((hXω s ⟨zero_le, hs.2⟩).comp hχ.tendsto_atTop)).mul_const
          _).add
          ((((hG''_cont.tendsto _).comp ((hXω s ⟨zero_le, hs.2⟩).comp hχ.tendsto_atTop)).const_mul
            (1 / 2)).mul_const _))
  have hIntDiff : Tendsto (fun k ↦ ∫ s in Ioc 0 t,
      ((1 / 2) * deriv (deriv G) (Xk (χ k) s ω)) * ((σm (ψ (χ k)) s ω) ^ 2 - (σ s ω) ^ 2)
        ∂nnvolume) atTop (𝓝 0) :=
    tendsto_integral_mul_sq_sub_sq (M := (1 / 2) * M) (by positivity)
      (fun k s ↦ by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_left (hG''_bdd _) (by norm_num))
      haes_g'' hσsqω (fun k ↦ hσmsqω (ψ (χ k)))
      (fun k ↦ (((hσmsqω (ψ (χ k))).add hσsqω).const_mul 2).mono'
        (((((hσm_bi (ψ (χ k))).isStronglyPredictable.sub hσ_bi.isStronglyPredictable).mono
          ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable.pow 2)
        (.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (σm (ψ (χ k)) s ω + σ s ω)]))
      (by simpa only [Function.comp_def, ψ, Pi.zero_apply] using hQσω.comp hχ.tendsto_atTop)
  have hInt_lim : Tendsto (fun k ↦ ∫ s in Ioc 0 t, (deriv G (Xk (χ k) s ω) * μ s ω +
        (1 / 2) * deriv (deriv G) (Xk (χ k) s ω) * (σm (ψ (χ k)) s ω) ^ 2) ∂nnvolume) atTop
      (𝓝 (∫ s in Ioc 0 t, (deriv G (X s ω) * μ s ω +
        (1 / 2) * deriv (deriv G) (X s ω) * (σ s ω) ^ 2) ∂nnvolume)) := by
    have hsum_lim := hIntA.add hIntDiff
    rw [add_zero] at hsum_lim
    refine hsum_lim.congr fun k ↦ ?_
    have hi1 : IntegrableOn (fun s ↦ deriv G (Xk (χ k) s ω) * μ s ω +
        (1 / 2) * deriv (deriv G) (Xk (χ k) s ω) * (σ s ω) ^ 2) (Ioc 0 t) nnvolume :=
      ((((hμω t).norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _)).const_mul M).mono'
        ((haes_g' k).mul (hμω t).aestronglyMeasurable) (.of_forall fun s ↦ by
          dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hG'_bdd _) (abs_nonneg _))).add
        ((hσsqω.const_mul ((1 / 2) * M)).mono' ((haes_g'' k).mul hσsqω.aestronglyMeasurable)
          (.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
              abs_of_nonneg (sq_nonneg (σ s ω))]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hG''_bdd _) (by norm_num))
              (sq_nonneg _)))
    have hi2 : IntegrableOn (fun s ↦ ((1 / 2) * deriv (deriv G) (Xk (χ k) s ω)) *
        ((σm (ψ (χ k)) s ω) ^ 2 - (σ s ω) ^ 2)) (Ioc 0 t) nnvolume :=
      ((((hσmsqω (ψ (χ k))).sub hσsqω).norm.const_mul ((1 / 2) * M)).mono'
        ((haes_g'' k).mul ((hσmsqω (ψ (χ k))).sub hσsqω).aestronglyMeasurable)
        (.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hG''_bdd _) (by norm_num))
            (abs_nonneg _)))
    rw [← integral_add hi1 hi2]; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  exact tendsto_nhds_unique hLHS ((hInt_lim.add hIω).congr fun k ↦ (hitoω (χ k)).symm)

private lemma ito_general_of_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W X μ σ : ℝ≥0 → Ω → ℝ} {G : ℝ → ℝ}
    (hX : IsItoProcess ℱ W P X μ σ) {M : ℝ} (hM : 0 ≤ M)
    (hG : ContDiff ℝ 2 G) (hG'_bdd : ∀ x, |deriv G x| ≤ M)
    (hG''_bdd : ∀ x, |deriv (deriv G) x| ≤ M) (t : ℝ≥0) :
    (fun ω ↦ G (X t ω)) =ᵐ[P] fun ω ↦ G (X 0 ω) +
      (∫ s in Ioc 0 t, (deriv G (X s ω) * μ s ω +
        (1 / 2) * deriv (deriv G) (X s ω) * (σ s ω) ^ 2) ∂nnvolume) +
      hX.isFilteredPreBrownian.localItoIntegral (fun s ω' ↦ deriv G (X s ω') * σ s ω') t ω := by
  classical
  have hW := hX.isFilteredPreBrownian
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hG'_cont : Continuous (deriv G) := hG.continuous_deriv (by norm_num)
  have hG'σ_loc : LocallyBrownianIntegrable ℱ P (fun s ω ↦ deriv G (X s ω) * σ s ω) :=
    locallyBrownianIntegrable_mul_of_ae_bdd (hG'_cont.comp_stronglyMeasurable
      hX.isStronglyPredictable_X) (.of_forall fun _ _ ↦ ⟨M, fun _ _ ↦ hG'_bdd _⟩)
      hX.locallyBrownianIntegrable_diff
  obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ :=
    hX.locallyBrownianIntegrable_diff.exists_isLocalizingSequence_brownianIntegrable
  have hXn_ito (n : ℕ) := hX.stoppedProcess (hτ_loc.isStoppingTime n)
  have hstep (n : ℕ) := ito_brownianIntegrable_of_bdd hW hX.ae_continuous_W hM
    (hXn_ito n).ae_integrableOn_drift (hτ_bi n)
    (hXn_ito n).isStronglyPredictable_X (hXn_ito n).ae_continuous_X
    ((hXn_ito n).eq_indist.trans <|
      (hW.localItoIntegral_eq_itoIntegral_indist hX.ae_continuous_W (hτ_bi n)).mono fun _ hω s ↦ by
        dsimp only; rw [hω s]) hG hG'_bdd hG''_bdd t
  have hH_bi (n : ℕ) := brownianIntegrable_ite_le_mul hM hG'_cont hG'_bdd
    (hXn_ito n).isStronglyPredictable_X (hτ_bi n) t
  filter_upwards [hτ_loc.tendsto_top, ae_all_iff.mpr hstep,
    ae_all_iff.mpr fun n ↦ hW.localItoIntegral_eq_itoIntegral_on_event_ae hX.ae_continuous_W
      hG'σ_loc (hH_bi n) t] with ω htop hst hloc
  obtain ⟨n, hn⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
  have h1 := hst n
  have hInt_eq : ∫ s in Ioc 0 t, (deriv G (stoppedProcess X (τ n) s ω) *
          (if (s : WithTop ℝ≥0) ≤ τ n ω then μ s ω else 0) +
        (1 / 2) * deriv (deriv G) (stoppedProcess X (τ n) s ω) *
          (if (s : WithTop ℝ≥0) ≤ τ n ω then σ s ω else 0) ^ 2) ∂nnvolume =
      ∫ s in Ioc 0 t, (deriv G (X s ω) * μ s ω +
        (1 / 2) * deriv (deriv G) (X s ω) * (σ s ω) ^ 2) ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      have hsle : (s : WithTop ℝ≥0) ≤ τ n ω := (WithTop.coe_le_coe.mpr hs.2).trans hn.le
      rw [stoppedProcess_eq_of_le hsle, ite_eq_left hsle, ite_eq_left hsle]
  have hIto_eq : hW.localItoIntegral (fun s ω' ↦ deriv G (X s ω') * σ s ω') t ω =
      hW.itoIntegral (fun s ω' ↦ if s ≤ t then deriv G (stoppedProcess X (τ n) s ω') *
        (if (s : WithTop ℝ≥0) ≤ τ n ω' then σ s ω' else 0) else 0) t ω :=
    hloc n fun s hs ↦ by
      have hsle : (s : WithTop ℝ≥0) ≤ τ n ω := (WithTop.coe_le_coe.mpr hs.2).trans hn.le
      rw [ite_eq_left hs.2, stoppedProcess_eq_of_le hsle, ite_eq_left hsle]
  have h0 : stoppedProcess X (τ n) 0 ω = X 0 ω :=
    stoppedProcess_eq_of_le (show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω from
      WithTop.coe_zero (α := ℝ≥0) ▸ bot_le)
  rw [stoppedProcess_eq_of_le hn.le, h0, hInt_eq, ← hIto_eq] at h1
  linarith

private lemma exists_exhaustion_contDiff_bdd_eqOn {U : Set ℝ} (hU : IsOpen U) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F U) :
    ∃ (O : ℕ → Set ℝ) (Fn : ℕ → ℝ → ℝ) (Mn : ℕ → ℝ),
      (∀ n, IsOpen (O n)) ∧ Monotone O ∧ (∀ x ∈ U, ∃ n, x ∈ O n) ∧
      ∀ n, 0 ≤ Mn n ∧ ContDiff ℝ 2 (Fn n) ∧
        (∀ x, |deriv (Fn n) x| ≤ Mn n ∧ |deriv (deriv (Fn n)) x| ≤ Mn n) ∧
        ∀ x ∈ O n, Fn n x = F x ∧ deriv (Fn n) x = deriv F x ∧
          deriv (deriv (Fn n)) x = deriv (deriv F) x := by
  classical
  let dU : ℝ → ℝ := fun x ↦ if U = univ then 1 else Metric.infDist x Uᶜ
  have hdU_cont : Continuous dU := by
    dsimp [dU]; split_ifs; exacts [continuous_const, Metric.continuous_infDist_pt Uᶜ]
  let O (n : ℕ) : Set ℝ := {x : ℝ | |x| < (n + 1 : ℝ) ∧ ((n + 1 : ℝ)⁻¹) < dU x}
  have hO_open (n : ℕ) : IsOpen (O n) :=
    (isOpen_lt continuous_abs continuous_const).inter (isOpen_lt continuous_const hdU_cont)
  have hO_mono : Monotone O := fun m n hmn x hx ↦ by
    have hmn' : (m + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hmn
    exact ⟨hx.1.trans_le hmn', (inv_anti₀ (by positivity) hmn').trans_lt hx.2⟩
  have hO_cover : ∀ x ∈ U, ∃ n, x ∈ O n := fun x hx ↦ by
    have hd_pos : 0 < dU x := by
      dsimp [dU]; split_ifs with hUu
      · exact zero_lt_one
      · exact (hU.isClosed_compl.notMem_iff_infDist_pos (Set.nonempty_compl.mpr hUu)).mp
          (by simpa using hx)
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt |x|; obtain ⟨n₂, hn₂⟩ := exists_nat_gt (dU x)⁻¹
    refine ⟨max n₁ n₂,
      hn₁.trans_le (by exact_mod_cast (le_max_left n₁ n₂).trans (Nat.le_succ _)), ?_⟩
    rw [inv_lt_comm₀ (by positivity) hd_pos]
    exact hn₂.trans_le (by exact_mod_cast (le_max_right n₁ n₂).trans (Nat.le_succ _))
  have hbuild (n : ℕ) : ∃ (G : ℝ → ℝ) (M : ℝ), 0 ≤ M ∧ ContDiff ℝ 2 G ∧
      (∀ x, |deriv G x| ≤ M ∧ |deriv (deriv G) x| ≤ M) ∧
      ∀ x ∈ O n, G x = F x ∧ deriv G x = deriv F x ∧ deriv (deriv G) x = deriv (deriv F) x := by
    let K : Set ℝ := {x : ℝ | |x| ≤ (n + 2 : ℝ) ∧ ((n + 2 : ℝ)⁻¹) ≤ dU x}
    let W : Set ℝ := O (n + 2)
    let C : Set ℝ := {x : ℝ | |x| ≤ (n + 3 : ℝ) ∧ ((n + 3 : ℝ)⁻¹) ≤ dU x}
    have hK_cl : IsClosed K :=
      (isClosed_le continuous_abs continuous_const).inter (isClosed_le continuous_const hdU_cont)
    have hC_cl : IsClosed C :=
      (isClosed_le continuous_abs continuous_const).inter (isClosed_le continuous_const hdU_cont)
    have hC_cpt : IsCompact C :=
      (isCompact_Icc (a := -(n + 3 : ℝ)) (b := (n + 3 : ℝ))).of_isClosed_subset hC_cl
        fun _ hx ↦ abs_le.mp hx.1
    have hKW : K ⊆ W := fun _ hx ↦ by
      have h1 : (n + 2 : ℝ) < ((n + 2 : ℕ) + 1 : ℝ) := by push_cast; linarith
      exact ⟨hx.1.trans_lt h1, (inv_strictAnti₀ (by positivity) h1).trans_le hx.2⟩
    have hWC : W ⊆ C := fun _ hx ↦ by
      have he : ((n + 2 : ℕ) : ℝ) + 1 = (n : ℝ) + 3 := by push_cast; ring
      exact ⟨by linarith [hx.1], by rw [← he]; exact hx.2.le⟩
    have hCU : C ⊆ U := fun x hx ↦ by
      by_cases hUu : U = univ
      · rw [hUu]; trivial
      · have hpos : 0 < Metric.infDist x Uᶜ := by
          have := hx.2; dsimp [dU] at this; rw [ite_eq_right hUu] at this
          exact lt_of_lt_of_le (by positivity) this
        by_contra hnot; linarith [Metric.infDist_zero_of_mem (show x ∈ Uᶜ from hnot)]
    obtain ⟨φ, hφ_cd, -, hφ_zero, hφ_one⟩ :=
      exists_contDiff_zero_iff_one_iff_of_isClosed (n := 2) (hO_open (n + 2)).isClosed_compl
        hK_cl (Set.disjoint_compl_left_iff_subset.mpr hKW)
    let G : ℝ → ℝ := fun x ↦ if x ∈ U then φ x * F x else 0
    have hG_z : ∀ x ∈ Cᶜ, G =ᶠ[𝓝 x] 0 := fun x hx ↦
      Filter.mem_of_superset (hC_cl.isOpen_compl.mem_nhds hx) fun y hy ↦ by
        have hφy : φ y = 0 := (hφ_zero y).mp (fun h ↦ hy (hWC h))
        dsimp [G]; split_ifs <;> simp [hφy]
    have hG_cd : ContDiff ℝ 2 G := by
      rw [contDiff_iff_contDiffAt]; intro x
      by_cases hxU : x ∈ U
      · exact (hφ_cd.contDiffAt.mul ((hF x hxU).contDiffAt (hU.mem_nhds hxU))).congr_of_eventuallyEq
          (Filter.mem_of_superset (hU.mem_nhds hxU) fun y hy ↦ by simp [G, hy])
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hG_z x (fun h ↦ hxU (hCU h)))
    obtain ⟨M₁, hM₁⟩ := hC_cpt.exists_bound_of_continuousOn
      (hG_cd.continuous_deriv (by norm_num)).continuousOn
    obtain ⟨M₂, hM₂⟩ := hC_cpt.exists_bound_of_continuousOn
      (continuous_deriv_deriv_of_contDiff_two hG_cd).continuousOn
    refine ⟨G, max (max M₁ M₂) 0, le_max_right _ _, hG_cd, fun x ↦ ?_, fun x hx ↦ ?_⟩
    · by_cases hxC : x ∈ C
      · exact ⟨(by simpa [Real.norm_eq_abs] using hM₁ x hxC : |deriv G x| ≤ M₁).trans
          ((le_max_left _ _).trans (le_max_left _ _)),
          (by simpa [Real.norm_eq_abs] using hM₂ x hxC : |deriv (deriv G) x| ≤ M₂).trans
          ((le_max_right _ _).trans (le_max_left _ _))⟩
      · have hG'z : deriv G =ᶠ[𝓝 x] 0 :=
          Filter.mem_of_superset (hC_cl.isOpen_compl.mem_nhds hxC) fun y hy ↦ by
            simpa using (hG_z y hy).deriv_eq
        rw [show deriv G x = 0 by simpa using (hG_z x hxC).deriv_eq,
          show deriv (deriv G) x = 0 by simpa using hG'z.deriv_eq, abs_zero]
        exact ⟨le_max_right _ _, le_max_right _ _⟩
    · have hO1K : O (n + 1) ⊆ K := fun _ hy ↦ by
        have he : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
        exact ⟨by linarith [hy.1], by rw [← he]; exact hy.2.le⟩
      have hevAt {y : ℝ} (hy : y ∈ O (n + 1)) : G =ᶠ[𝓝 y] F :=
        Filter.mem_of_superset ((hO_open (n + 1)).mem_nhds hy) fun z hz ↦ by
          have hzK := hO1K hz
          simp [G, hCU (hWC (hKW hzK)), (hφ_one z).mp hzK]
      have hx1 : x ∈ O (n + 1) := hO_mono (Nat.le_succ n) hx
      have hev' : deriv G =ᶠ[𝓝 x] deriv F :=
        Filter.mem_of_superset ((hO_open (n + 1)).mem_nhds hx1) fun y hy ↦ (hevAt hy).deriv_eq
      exact ⟨(hevAt hx1).self_of_nhds, (hevAt hx1).deriv_eq, hev'.deriv_eq⟩
  choose Fn Mn hMn using hbuild
  exact ⟨O, Fn, Mn, hO_open, hO_mono, hO_cover, hMn⟩

private lemma ae_derivs_and_drift_of_contDiffOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μ σ) {U : Set ℝ} (hU : IsOpen U) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F U) (hXU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ U) :
    IsStronglyPredictable ℱ (fun s ω ↦ deriv F (X s ω)) ∧
    IsStronglyPredictable ℱ (fun s ω ↦ deriv (deriv F) (X s ω)) ∧
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ deriv F (X s ω) * σ s ω) ∧
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ deriv F (X s ω) * μ s ω +
      (1 / 2) * deriv (deriv F) (X s ω) * (σ s ω) ^ 2) (Ioc 0 T) nnvolume := by
  obtain ⟨O, _, Mn, hO_open, hO_mono, hO_cover, hFn⟩ := exists_exhaustion_contDiff_bdd_eqOn hU hF
  have hF'_pred : IsStronglyPredictable ℱ (fun s ω ↦ deriv F (X s ω)) :=
    ((measurable_deriv F).comp hX.isStronglyPredictable_X.measurable).stronglyMeasurable
  have hF''_pred : IsStronglyPredictable ℱ (fun s ω ↦ deriv (deriv F) (X s ω)) :=
    ((measurable_deriv (deriv F)).comp hX.isStronglyPredictable_X.measurable).stronglyMeasurable
  have hbdd : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T,
      |deriv F (X s ω)| ≤ C ∧ |deriv (deriv F) (X s ω)| ≤ C := by
    filter_upwards [hX.ae_continuous_X, hXU] with ω hcX hUω T
    obtain ⟨n, hn⟩ := (isCompact_Icc.image hcX).elim_directed_cover O hO_open
      (by rintro _ ⟨s, -, rfl⟩; exact mem_iUnion.mpr (hO_cover _ (hUω s))) hO_mono.directed_le
    refine ⟨Mn n, fun s hs ↦ ?_⟩
    have h1 := (hFn n).2.2.2 _ (hn ⟨s, ⟨zero_le, hs.2⟩, rfl⟩)
    rw [← h1.2.1, ← h1.2.2]; exact (hFn n).2.2.1 _
  have hσ2_pred : IsStronglyPredictable ℱ (fun s ω ↦ (σ s ω) ^ 2) :=
    hX.locallyBrownianIntegrable_diff.isStronglyPredictable.pow 2
  refine ⟨hF'_pred, hF''_pred,
    locallyBrownianIntegrable_mul_of_ae_bdd hF'_pred
      (hbdd.mono fun _ h T ↦ let ⟨C, hC⟩ := h T; ⟨C, fun s hs ↦ (hC s hs).1⟩)
      hX.locallyBrownianIntegrable_diff, ?_⟩
  have h1 := ae_integrableOn_of_locallyBounded hF'_pred hX.stronglyPredictable_drift
    (hbdd.mono fun _ h T ↦ let ⟨C, hC⟩ := h T; ⟨C, fun s hs ↦ (hC s hs).1⟩) hX.ae_integrableOn_drift
  have h2 := ae_integrableOn_of_locallyBounded (hF''_pred.const_mul (1 / 2)) hσ2_pred
    (hbdd.mono fun _ h T ↦ let ⟨C, hC⟩ := h T; ⟨(1 / 2) * max C 0, fun s hs ↦ by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul_of_nonneg_left ((hC s hs).2.trans (le_max_left _ _)) (by norm_num)⟩)
    hX.locallyBrownianIntegrable_diff.ae_integrableOn_sq
  filter_upwards [h1, h2] with _ i1 i2 T; exact (i1 T).add (i2 T)

end ItoFormulaPrivate

/-! ### 2. Public one-dimensional `C²` Itô formulas on open domains `U ⊆ ℝ` -/

namespace ProbabilityTheory

section ItoFormulaPublic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}

/-- **One-dimensional `C²` Itô formula on an open set `U ⊆ ℝ` (indistinguishability form)**:
if `X` is a continuous Brownian Itô process with drift `μ` and diffusion `σ` taking values in an
open set `U ⊆ ℝ` almost surely, and `F : ℝ → ℝ` is `C²` on `U`, then `F ∘ X` satisfies
$$F(X_t) = F(X_0) + \int_0^t \bigl(F'(X_s)\mu_s + \tfrac{1}{2} F''(X_s)\sigma_s^2\bigr)\,ds
  + \int_0^t F'(X_s)\sigma_s\,dW_s$$
up to `P`-indistinguishability. -/
theorem IsItoProcess.comp_contDiffOn_indist (hX : IsItoProcess ℱ W P X μ σ)
    {U : Set ℝ} (hU : IsOpen U) {F : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hXU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ U) :
    (fun t ω ↦ F (X t ω)) ≡ᵐ[P] fun t ω ↦
      F (X 0 ω) +
        (∫ s in Ioc 0 t, (deriv F (X s ω) * μ s ω +
          (1 / 2) * deriv (deriv F) (X s ω) * (σ s ω) ^ 2) ∂nnvolume) +
        hX.isFilteredPreBrownian.localItoIntegral (fun s ω ↦ deriv F (X s ω) * σ s ω) t ω := by
  have hW := hX.isFilteredPreBrownian
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨O, Fn, Mn, hO_open, hO_mono, hO_cover, hFn⟩ := exists_exhaustion_contDiff_bdd_eqOn hU hF
  obtain ⟨-, -, hF'σ_loc, hdrift_int⟩ := ae_derivs_and_drift_of_contDiffOn hX hU hF hXU
  have hFX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ F (X t ω)) := by
    filter_upwards [hX.ae_continuous_X, hXU] with _ hcX hUω
    exact hF.continuousOn.comp_continuous hcX hUω
  have hRHS_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ F (X 0 ω) +
      (∫ s in Ioc 0 t, (deriv F (X s ω) * μ s ω +
        (1 / 2) * deriv (deriv F) (X s ω) * (σ s ω) ^ 2) ∂nnvolume) +
      hW.localItoIntegral (fun s ω ↦ deriv F (X s ω) * σ s ω) t ω) := by
    filter_upwards [hdrift_int, hW.ae_continuous_localItoIntegral hX.ae_continuous_W hF'σ_loc]
      with _ hi hcI
    exact (continuous_const.add (continuous_integral_Ioc_of_forall_integrable hi)).add hcI
  rw [indist_iff_forall_ae_eq hFX_cont hRHS_cont]; intro t
  have hFn_loc (n : ℕ) : LocallyBrownianIntegrable ℱ P (fun s ω ↦ deriv (Fn n) (X s ω) * σ s ω) :=
    locallyBrownianIntegrable_mul_of_ae_bdd
      (((hFn n).2.1.continuous_deriv (by norm_num)).comp_stronglyMeasurable
        hX.isStronglyPredictable_X)
      (.of_forall fun _ _ ↦ ⟨Mn n, fun _ _ ↦ ((hFn n).2.2.1 _).1⟩)
      hX.locallyBrownianIntegrable_diff
  filter_upwards [hX.ae_continuous_X, hXU,
    ae_all_iff.mpr fun n ↦ ito_general_of_bdd hX (hFn n).1 (hFn n).2.1
      (fun x ↦ ((hFn n).2.2.1 x).1) (fun x ↦ ((hFn n).2.2.1 x).2) t,
    ae_all_iff.mpr fun n ↦ (hW.localItoIntegral_sub_indist hX.ae_continuous_W (hFn_loc n)
      hF'σ_loc).ae_eq_eval t,
    ae_all_iff.mpr fun n ↦ hW.localItoIntegral_eq_zero_on_event_ae hX.ae_continuous_W
      ((hFn_loc n).sub hF'σ_loc) t] with ω hcX hUω hito_n hsub_n hzero_n
  obtain ⟨n, hn⟩ := (isCompact_Icc.image hcX).elim_directed_cover O hO_open
    (by rintro _ ⟨s, -, rfl⟩; exact mem_iUnion.mpr (hO_cover _ (hUω s))) hO_mono.directed_le
  have hmem (s : ℝ≥0) (hs : s ∈ Icc 0 t) : X s ω ∈ O n := hn ⟨s, hs, rfl⟩
  have hInt_eq : ∫ s in Ioc 0 t, (deriv (Fn n) (X s ω) * μ s ω +
        (1 / 2) * deriv (deriv (Fn n)) (X s ω) * (σ s ω) ^ 2) ∂nnvolume =
      ∫ s in Ioc 0 t, (deriv F (X s ω) * μ s ω +
        (1 / 2) * deriv (deriv F) (X s ω) * (σ s ω) ^ 2) ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      have h1 := (hFn n).2.2.2 _ (hmem s ⟨zero_le, hs.2⟩); rw [h1.2.1, h1.2.2]
  have hIto_eq : hW.localItoIntegral (fun s ω' ↦ deriv (Fn n) (X s ω') * σ s ω') t ω =
      hW.localItoIntegral (fun s ω' ↦ deriv F (X s ω') * σ s ω') t ω := by
    have h0 := hzero_n n fun s hs ↦ by
      simp [Pi.sub_apply, ((hFn n).2.2.2 _ (hmem s ⟨zero_le, hs.2⟩)).2.1]
    have hsub := hsub_n n; simp only [Pi.sub_apply] at hsub; linarith
  have hn_eq := hito_n n
  rw [((hFn n).2.2.2 _ (hmem t ⟨zero_le, le_rfl⟩)).1,
    ((hFn n).2.2.2 _ (hmem 0 ⟨le_rfl, zero_le⟩)).1, hInt_eq, hIto_eq] at hn_eq
  exact hn_eq

/-- **One-dimensional `C²` Itô formula on an open set `U ⊆ ℝ` (`IsItoProcess` form)**: for a
measurable `F : ℝ → ℝ` that is `C²` on an open set `U` containing the paths of `X` almost surely,
`F ∘ X` is a continuous Brownian Itô process with drift `F'(X) μ + (1 / 2) F''(X) σ²` and
diffusion `F'(X) σ`. -/
theorem IsItoProcess.comp_contDiffOn (hX : IsItoProcess ℱ W P X μ σ)
    {U : Set ℝ} (hU : IsOpen U) {F : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F U) (hF_meas : Measurable F)
    (hXU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ U) :
    IsItoProcess ℱ W P (fun t ω ↦ F (X t ω))
      (fun t ω ↦ deriv F (X t ω) * μ t ω + (1 / 2) * deriv (deriv F) (X t ω) * (σ t ω) ^ 2)
      (fun t ω ↦ deriv F (X t ω) * σ t ω) := by
  obtain ⟨hF'_pred, hF''_pred, hF'σ_loc, hdrift_int⟩ :=
    ae_derivs_and_drift_of_contDiffOn hX hU hF hXU
  exact ⟨hX.isFilteredPreBrownian, hX.ae_continuous_W,
    (hF_meas.comp hX.isStronglyPredictable_X.measurable).stronglyMeasurable,
    by filter_upwards [hX.ae_continuous_X, hXU] with _ hcX hUω
       exact hF.continuousOn.comp_continuous hcX hUω,
    (hF'_pred.mul hX.stronglyPredictable_drift).add
      ((hF''_pred.const_mul (1 / 2)).mul
        (hX.locallyBrownianIntegrable_diff.isStronglyPredictable.pow 2)),
    hdrift_int, hF'σ_loc, hX.comp_contDiffOn_indist hU hF hXU⟩

/-- **Global one-dimensional `C²` Itô formula**: for any `F : ℝ → ℝ` with `ContDiff ℝ 2 F`,
`F ∘ X` is a continuous Brownian Itô process with drift `F'(X) μ + (1 / 2) F''(X) σ²` and
diffusion `F'(X) σ`. -/
theorem IsItoProcess.comp_contDiff (hX : IsItoProcess ℱ W P X μ σ)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    IsItoProcess ℱ W P (fun t ω ↦ F (X t ω))
      (fun t ω ↦ deriv F (X t ω) * μ t ω + (1 / 2) * deriv (deriv F) (X t ω) * (σ t ω) ^ 2)
      (fun t ω ↦ deriv F (X t ω) * σ t ω) :=
  hX.comp_contDiffOn isOpen_univ hF.contDiffOn hF.continuous.measurable
    (.of_forall fun _ _ ↦ trivial)

/-- **Stopped one-dimensional `C²` Itô formula on an open set `U ⊆ ℝ`**: if `X` remains inside an
open set `U` up to an `ℱ`-stopping time `τ` almost surely, and `F` is measurable and `C²` on `U`,
then `stoppedProcess (F ∘ X) τ` is a continuous Brownian Itô process with `1_{⟦0, τ⟧}`-cut drift
and diffusion. -/
theorem IsItoProcess.stoppedProcess_comp_contDiffOn (hX : IsItoProcess ℱ W P X μ σ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {U : Set ℝ} (hU : IsOpen U) {F : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F U) (hF_meas : Measurable F)
    (hXU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → X t ω ∈ U) :
    IsItoProcess ℱ W P (MeasureTheory.stoppedProcess (fun t ω ↦ F (X t ω)) τ)
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        deriv F (X t ω) * μ t ω + (1 / 2) * deriv (deriv F) (X t ω) * (σ t ω) ^ 2 else 0)
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then deriv F (X t ω) * σ t ω else 0) := by
  have hstop_mem : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, MeasureTheory.stoppedProcess X τ t ω ∈ U := by
    filter_upwards [hXU] with ω hω t
    by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · rw [stoppedProcess_eq_of_le hle]; exact hω t hle
    · cases hτw : τ ω with
      | top => exact absurd (hτw ▸ le_top) hle
      | coe u =>
        rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le, show (τ ω).untopA = u by rw [hτw]; rfl]
        exact hω u (hτw ▸ le_rfl)
  have hbase := (hX.stoppedProcess hτ).comp_contDiffOn hU hF hF_meas hstop_mem
  have hX_eq : (fun (t : ℝ≥0) ω ↦ F (MeasureTheory.stoppedProcess X τ t ω)) =
      MeasureTheory.stoppedProcess (fun t ω ↦ F (X t ω)) τ := by
    ext t ω; by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · simp only [stoppedProcess_eq_of_le hle]
    · simp only [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]
  have hμ_eq : (fun (t : ℝ≥0) ω ↦ deriv F (MeasureTheory.stoppedProcess X τ t ω) *
        (if (t : WithTop ℝ≥0) ≤ τ ω then μ t ω else 0) +
      (1 / 2) * deriv (deriv F) (MeasureTheory.stoppedProcess X τ t ω) *
        (if (t : WithTop ℝ≥0) ≤ τ ω then σ t ω else 0) ^ 2) =
      fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        deriv F (X t ω) * μ t ω + (1 / 2) * deriv (deriv F) (X t ω) * (σ t ω) ^ 2 else 0 := by
    ext t ω; by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · simp only [hle, ↓reduceIte, stoppedProcess_eq_of_le hle]
    · simp only [hle, ↓reduceIte, mul_zero, zero_pow two_ne_zero, add_zero]
  have hσ_eq : (fun (t : ℝ≥0) ω ↦ deriv F (MeasureTheory.stoppedProcess X τ t ω) *
        (if (t : WithTop ℝ≥0) ≤ τ ω then σ t ω else 0)) =
      fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then deriv F (X t ω) * σ t ω else 0 := by
    ext t ω; by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · simp only [hle, ↓reduceIte, stoppedProcess_eq_of_le hle]
    · simp only [hle, ↓reduceIte, mul_zero]
  rwa [hX_eq, hμ_eq, hσ_eq] at hbase

end ItoFormulaPublic

/-! ### 3. Domain-authentic positive and negative `[Nontrivial]` witnesses -/

section Witnesses

private lemma deriv_sq_and_second :
    deriv (fun x : ℝ ↦ x ^ 2) = (fun x : ℝ ↦ 2 * x) ∧
    deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ : ℝ ↦ (2 : ℝ) := by
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
    ext x; simp [pow_one, mul_comm]
  refine ⟨hd1, ?_⟩
  rw [hd1]; ext x; simp

private lemma gluedWiener_sq_isItoProcess :
    let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    IsItoProcess (Filtration.natural gluedWienerProcess hm) gluedWienerProcess
      stdWienerInfinitePi (fun t ω ↦ gluedWienerProcess t ω ^ 2) (fun _ _ ↦ 1)
      (fun t ω ↦ 2 * gluedWienerProcess t ω) := by
  intro hm
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hcW := continuous_gluedWienerProcess
  have hF : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) := by
    simpa only [id_eq] using (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2
  have hpred : IsStronglyPredictable (Filtration.natural gluedWienerProcess hm)
      gluedWienerProcess :=
    (Filtration.stronglyAdapted_natural hm).isStronglyPredictable_of_continuous hcW
  have hcomp := (IsItoProcess.of_brownian hW (.of_forall hcW) hpred).comp_contDiff hF
  obtain ⟨hd1, hd2⟩ := deriv_sq_and_second
  have hμ_eq : (fun t ω ↦ deriv (fun x : ℝ ↦ x ^ 2) (gluedWienerProcess t ω) *
      (0 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) t ω +
      (1 / 2) * deriv (deriv (fun x : ℝ ↦ x ^ 2)) (gluedWienerProcess t ω) *
        ((1 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) t ω) ^ 2) = fun _ _ ↦ (1 : ℝ) := by
    ext t ω; rw [hd2, hd1]; norm_num
  have hσ_eq : (fun t ω ↦ deriv (fun x : ℝ ↦ x ^ 2) (gluedWienerProcess t ω) *
      (1 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) t ω) =
      fun t ω ↦ 2 * gluedWienerProcess t ω := by
    ext t ω; rw [hd1]; simp
  rwa [hμ_eq, hσ_eq] at hcomp

/-- **Positive witness on Wiener space**: on `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`,
the squared standard Brownian motion `W_t^2` satisfies `IsItoProcess` with drift `1` and diffusion
`2 * W_t`, giving `W_t^2 = t + 2 ∫_0^t W_s dW_s` up to indistinguishability. -/
theorem exists_isItoProcess_brownian_sq :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (hW : IsFilteredPreBrownianReal ℱ W P),
      Nontrivial Ω ∧
      IsItoProcess ℱ W P (fun t ω ↦ W t ω ^ 2) (fun _ _ ↦ 1) (fun t ω ↦ 2 * W t ω) ∧
      (fun t ω ↦ W t ω ^ 2) ≡ᵐ[P] fun t ω ↦
        (t : ℝ) + hW.localItoIntegral (fun s ω' ↦ 2 * W s ω') t ω := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hcomp := gluedWiener_sq_isItoProcess
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    Filtration.natural gluedWienerProcess hm, gluedWienerProcess,
    hcomp.isFilteredPreBrownian,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    hcomp, ?_⟩
  filter_upwards [hcomp.eq_indist] with ω hω t
  have ht := hω t
  rwa [gluedWienerProcess_zero, zero_pow two_ne_zero, zero_add, setIntegral_const, smul_eq_mul,
    mul_one, Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal] at ht

/-- **Negative witness on Wiener space**: omitting the Itô correction `+ t` breaks `IsItoProcess`,
since `W_t^2` does not satisfy `IsItoProcess` with drift `0` and diffusion `2 * W_t`. -/
theorem exists_not_isItoProcess_wrong_drift :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsFilteredPreBrownianReal ℱ W P ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      ¬ IsItoProcess ℱ W P (fun t ω ↦ W t ω ^ 2) 0 (fun t ω ↦ 2 * W t ω) := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hgood := gluedWiener_sq_isItoProcess
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    Filtration.natural gluedWienerProcess hm, gluedWienerProcess,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    hgood.isFilteredPreBrownian, continuous_gluedWienerProcess, fun hbad ↦ ?_⟩
  have hae : ∀ᵐ ω ∂stdWienerInfinitePi, (1 : ℝ) = 0 := by
    filter_upwards [hgood.eq_indist, hbad.eq_indist] with ω hg hb
    have h1 := hg 1; have h2 := hb 1
    simp only [Pi.zero_apply, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, NNReal.coe_one, integral_zero] at h1 h2
    linarith
  obtain ⟨_, h10⟩ := hae.exists
  exact one_ne_zero h10

end Witnesses

end ProbabilityTheory

end
end
