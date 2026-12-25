module

public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import TauCeti.Probability.BrownianMotion.QuadraticVariation
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Martingale.LpLimit
import TauCeti.Probability.Martingale.MaximalInequality.L2
import TauCeti.Probability.Process.StoppingApproximation
import TauCeti.Topology.Instances.Real.DyadicGrid

/-!
# Continuous-Time Doob `L²` Maximal Inequality, Optional Stopping, and Witnesses

This module establishes the continuous-time Doob `L²` maximal inequality, continuous-time optional
stopping for continuous martingales, the pushforward identity for `timeMeasure`, maximal bounds for
the Brownian Itô integral, and domain-authentic `[Nontrivial]` witnesses:
1. Continuous-time Doob `L²` maximal inequality (`MeasureTheory.Martingale.memLp_sSup_abs_Icc`,
   `MeasureTheory.Martingale.integral_sq_sSup_abs_Icc_le`) and optional stopping for sample-path
   continuous martingales (`MeasureTheory.Martingale.stoppedProcess_of_continuous`).
2. Lebesgue pushforward of `timeMeasure` (`TauCeti.Probability.map_coe_timeMeasure`) and Doob `L²`
   maximal bounds for `IsFilteredPreBrownianReal.itoIntegral`.
3. Positive and negative witnesses on nontrivial probability spaces
   (`ProbabilityTheory.exists_isBrownianItoIntegral_sq_eq_one_third`,
   `ProbabilityTheory.exists_not_isBrownianItoIntegral`,
   `ProbabilityTheory.exists_isStronglyPredictable_not_brownianIntegrable`).

## Main declarations

* `MeasureTheory.Martingale.memLp_sSup_abs_Icc`,
  `MeasureTheory.Martingale.integral_sq_sSup_abs_Icc_le`,
  `MeasureTheory.Martingale.stoppedProcess_of_continuous`
* `TauCeti.Probability.map_coe_timeMeasure`
* `TauCeti.Probability.IsFilteredPreBrownianReal.memLp_sSup_abs_itoIntegral`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.integral_sq_sSup_abs_itoIntegral_le`
* `ProbabilityTheory.exists_isBrownianItoIntegral_sq_eq_one_third`,
  `ProbabilityTheory.exists_not_isBrownianItoIntegral`,
  `ProbabilityTheory.exists_isStronglyPredictable_not_brownianIntegrable`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Continuous-time Doob `L²` maximal inequality and optional stopping -/

private noncomputable def dyadicT (T : ℝ≥0) (k j : ℕ) : ℝ≥0 :=
  ((min j (2 ^ k) : ℕ) : ℝ≥0) * T / (2 : ℝ≥0) ^ k

private lemma dyadicT_mono (T : ℝ≥0) (k : ℕ) : Monotone (dyadicT T k) :=
  fun _ _ hij ↦ by dsimp [dyadicT]; gcongr

private lemma dyadicT_le (T : ℝ≥0) (k j : ℕ) : dyadicT T k j ≤ T := by
  dsimp [dyadicT]; rw [div_le_iff₀ (by positivity)]
  simpa [mul_comm] using mul_le_mul_right
    (by exact_mod_cast min_le_right j (2 ^ k) : ((min j (2 ^ k) : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ k) T

private lemma dyadicT_last (T : ℝ≥0) (k : ℕ) : dyadicT T k (2 ^ k) = T := by
  dsimp [dyadicT]
  rw [min_self, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]

private lemma dyadicT_step (T : ℝ≥0) (k j : ℕ) :
    dyadicT T k j = dyadicT T (k + 1) (2 * j) := by
  dsimp [dyadicT]; rw [pow_succ', Nat.mul_min_mul_left, Nat.cast_mul, Nat.cast_ofNat, pow_succ']
  field_simp

private lemma sSup_image_Icc_eq_iSup_partialSups {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    sSup (f '' Set.Icc 0 T) = ⨆ k : ℕ, partialSups (fun j ↦ f (dyadicT T k j)) (2 ^ k) := by
  have hbdd : BddAbove (f '' Icc 0 T) := (isCompact_Icc.image hf).bddAbove
  have hle (k j : ℕ) : f (dyadicT T k j) ≤ sSup (f '' Icc 0 T) :=
    le_csSup hbdd ⟨dyadicT T k j, ⟨zero_le, dyadicT_le T k j⟩, rfl⟩
  have hbdd_k : BddAbove
      (range fun k : ℕ ↦ partialSups (fun j ↦ f (dyadicT T k j)) (2 ^ k)) := by
    refine ⟨sSup (f '' Icc 0 T), ?_⟩; rintro _ ⟨k, rfl⟩; dsimp only; rw [partialSups_apply]
    exact sup'_le _ _ fun j _ ↦ hle k j
  apply le_antisymm
  · refine csSup_le ⟨f 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let t_real : Set.Icc (0 : ℝ) T := ⟨(t : ℝ), ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht.2⟩⟩
    have hcont : Continuous (fun x : Set.Icc (0 : ℝ) T ↦ f ⟨x.1, x.2.1⟩) :=
      hf.comp (Continuous.subtype_mk continuous_subtype_val _)
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
    obtain ⟨x, hdist, hx_mem⟩ :=
      Metric.dense_iff.mp (dense_iUnion_range_dyadicPoint T.coe_nonneg) t_real δ hδ
    obtain ⟨k, j, rfl⟩ := Set.mem_iUnion.mp hx_mem
    have hx_eq : (⟨(dyadicPoint T.coe_nonneg k j).1, (dyadicPoint T.coe_nonneg k j).2.1⟩ : ℝ≥0) =
        dyadicT T k j := by
      ext; dsimp [dyadicT]; rw [min_eq_left (Nat.le_of_lt_succ j.isLt)]; push_cast
      simp [coe_dyadicPoint, mul_div_assoc]
    have hlt : |f (dyadicT T k j) - f t| < ε := by
      simpa only [Real.dist_eq, hx_eq, show (⟨t_real.1, t_real.2.1⟩ : ℝ≥0) = t by ext; rfl]
        using hclose (Metric.mem_ball.mp hdist)
    have hfj : f (dyadicT T k j) ≤
        ⨆ m : ℕ, partialSups (fun i ↦ f (dyadicT T m i)) (2 ^ m) := by
      refine le_trans ?_ (le_ciSup hbdd_k k)
      rw [partialSups_apply]
      exact Finset.le_sup' (f := fun i ↦ f (dyadicT T k i))
        (Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.isLt))
    linarith [(abs_lt.mp hlt).1]
  · refine ciSup_le fun k ↦ ?_
    rw [partialSups_apply]; exact sup'_le _ _ fun j _ ↦ hle k j

private lemma partialSups_meas_and_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : ℕ → Ω → ℝ} (hg_meas : ∀ j, StronglyMeasurable (g j))
    (m : ℕ) (hg_lp : ∀ j ≤ m, MemLp (g j) 2 P) :
    StronglyMeasurable (partialSups g m) ∧ MemLp (partialSups g m) 2 P := by
  rw [partialSups_apply]
  exact ⟨sup'_induction _ _ (fun _ hf _ hg ↦ hf.sup hg) fun j _ ↦ hg_meas j,
    sup'_induction _ _ (p := fun h ↦ MemLp h 2 P) (fun _ hf _ hg ↦ hf.sup hg)
      fun j hj ↦ hg_lp j (Finset.mem_Iic.mp hj)⟩

namespace MeasureTheory.Martingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

private lemma memLp_and_integral_sq_sSup_abs_Icc_le
    (hM : Martingale M ℱ P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (T : ℝ≥0) (hMT : MemLp (M T) 2 P) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)) 2 P ∧
      ∫ ω, (sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)) ^ 2 ∂P ≤ 4 * ∫ ω, M T ω ^ 2 ∂P := by
  let mGrid (k : ℕ) : ℕ := 2 ^ k
  let g (k j : ℕ) (ω : Ω) : ℝ := ‖M (dyadicT T k j) ω‖
  let S (k : ℕ) : Ω → ℝ := partialSups (g k) (mGrid k)
  let 𝒢 (k : ℕ) : Filtration ℕ mΩ :=
    ⟨fun j ↦ ℱ (dyadicT T k j), fun _ _ hij ↦ ℱ.mono (dyadicT_mono T k hij), fun _ ↦ ℱ.le _⟩
  have hMk (k : ℕ) : Martingale (fun j ↦ M (dyadicT T k j)) (𝒢 k) P :=
    ⟨fun _ ↦ hM.stronglyAdapted _, fun _ _ hij ↦ hM.condExp_ae_eq (dyadicT_mono T k hij)⟩
  have hSk_eval (k : ℕ) (ω : Ω) : S k ω = partialSups (fun j ↦ g k j ω) (mGrid k) :=
    Pi.partialSups_apply (g k) (mGrid k) ω
  have hSk_nn (k : ℕ) (ω : Ω) : 0 ≤ S k ω := by
    rw [hSk_eval]; exact (norm_nonneg _).trans (le_partialSups (fun j ↦ g k j ω) (mGrid k))
  have hSk_props (k : ℕ) : StronglyMeasurable (S k) ∧ MemLp (S k) 2 P :=
    partialSups_meas_and_memLp
      (fun j ↦ ((hM.stronglyAdapted (dyadicT T k j)).mono (ℱ.le _)).norm) (mGrid k)
      (fun _ hj ↦ (hMk k).norm.memLp_of_le hj (.of_forall fun _ ↦ norm_nonneg _) one_le_two
        (by simpa only [g, mGrid, dyadicT_last] using hMT.norm))
  have hSk_bound (k : ℕ) : ∫ ω, S k ω ^ 2 ∂P ≤ 4 * ∫ ω, M T ω ^ 2 ∂P := by
    simpa only [S, g, mGrid, dyadicT_last, Real.norm_eq_abs, sq_abs] using
      (hMk k).integral_sq_partialSups_norm_le (mGrid k)
        (by simpa only [mGrid, dyadicT_last] using hMT)
  have hSk_mono (ω : Ω) : Monotone (fun k ↦ S k ω) := monotone_nat_of_le_succ fun k ↦ by
    rw [hSk_eval k ω, hSk_eval (k + 1) ω, partialSups_apply, partialSups_apply]
    refine sup'_le _ _ fun j hj ↦ ?_
    dsimp only [g]; rw [dyadicT_step T k j]
    exact le_sup' (f := fun i ↦ ‖M (dyadicT T (k + 1) i) ω‖)
      (by simp only [Finset.mem_Iic, mGrid, pow_succ'] at hj ⊢; exact Nat.mul_le_mul_left 2 hj)
  let S_lim (ω : Ω) : ℝ := sSup ((fun t ↦ |M t ω|) '' Icc 0 T)
  have hae_tendsto : ∀ᵐ ω ∂P, Tendsto (fun k ↦ S k ω) atTop (𝓝 (S_lim ω)) := by
    filter_upwards [hc] with ω hω
    have heq (k : ℕ) : S k ω = partialSups (fun j ↦ |M (dyadicT T k j) ω|) (2 ^ k) := by
      rw [hSk_eval k ω]; simp only [g, mGrid, Real.norm_eq_abs]
    have hbdd_k : BddAbove (range fun k ↦ S k ω) := by
      refine ⟨S_lim ω, ?_⟩; rintro _ ⟨k, rfl⟩; dsimp only; rw [heq k, partialSups_apply]
      exact sup'_le _ _ fun j _ ↦ le_csSup (isCompact_Icc.image hω.abs).bddAbove
        ⟨dyadicT T k j, ⟨zero_le, dyadicT_le T k j⟩, rfl⟩
    rw [show S_lim ω = ⨆ k : ℕ, S k ω by
      simp_rw [heq]; exact sSup_image_Icc_eq_iSup_partialSups hω.abs T]
    exact tendsto_atTop_ciSup (hSk_mono ω) hbdd_k
  have hS_aem : AEStronglyMeasurable S_lim P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hSk_props k).1.aestronglyMeasurable)
      hae_tendsto
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (S_lim ω ^ 2) ∂P ≤
      ENNReal.ofReal (4 * ∫ ω, M T ω ^ 2 ∂P) := by
    have hae_sq : (fun ω ↦ ENNReal.ofReal (S_lim ω ^ 2)) =ᵐ[P]
        fun ω ↦ ⨆ k : ℕ, ENNReal.ofReal (S k ω ^ 2) :=
      hae_tendsto.mono fun ω hω ↦ tendsto_nhds_unique
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hω.pow 2))
        (tendsto_atTop_iSup fun i j hij ↦ ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ (hSk_nn i ω) (hSk_mono ω hij) 2))
    rw [lintegral_congr_ae hae_sq, lintegral_iSup
      (fun k ↦ ((hSk_props k).1.measurable.pow_const 2).ennreal_ofReal)
      (fun i j hij ω ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hSk_nn i ω) (hSk_mono ω hij) 2))]
    exact iSup_le fun k ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hSk_props k).2.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hSk_bound k)
  have hint_sq : Integrable (fun ω ↦ S_lim ω ^ 2) P :=
    ⟨hS_aem.pow 2, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr
      (hlint_le.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq hS_aem).mpr hint_sq, ?_⟩
  rwa [← ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ sq_nonneg _)]

/-- Running maximum `sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)` of an a.s. continuous `L²(P)`
martingale belongs to `L²(P)`. -/
theorem memLp_sSup_abs_Icc (hM : Martingale M ℱ P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (T : ℝ≥0) (hMT : MemLp (M T) 2 P) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)) 2 P :=
  (hM.memLp_and_integral_sq_sSup_abs_Icc_le hc T hMT).1

/-- **Continuous-time Doob `L²` maximal inequality** on `[0, T]`. -/
theorem integral_sq_sSup_abs_Icc_le (hM : Martingale M ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) (T : ℝ≥0) (hMT : MemLp (M T) 2 P) :
    ∫ ω, (sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)) ^ 2 ∂P ≤ 4 * ∫ ω, M T ω ^ 2 ∂P :=
  (hM.memLp_and_integral_sq_sSup_abs_Icc_le hc T hMT).2

/-- **Continuous-time optional stopping for continuous martingales**: stopping a sample-path
continuous real martingale on a finite measure space at any `ℱ`-stopping time `τ` yields an
`ℱ`-martingale. -/
theorem stoppedProcess_of_continuous (hM : Martingale M ℱ P)
    (hc : ∀ ω, Continuous (fun t ↦ M t ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    Martingale (stoppedProcess M τ) ℱ P := by
  have hY_sa : StronglyAdapted ℱ (stoppedProcess M τ) :=
    (((hM.stronglyAdapted.isStronglyPredictable_of_continuous hc).isStronglyProgressive
      ).stoppedProcess hτ).stronglyAdapted
  let τd (d : ℕ) (ω : Ω) : WithTop ℝ≥0 := dyadicCeilTime d (τ ω)
  have hMd (d : ℕ) : Martingale (stoppedProcess M (τd d)) ℱ P :=
    hM.stoppedProcess_of_countable_range (hτ.dyadicCeilTime d) (countable_range_dyadicCeilTime τ d)
  refine martingale_of_tendsto_eLpNorm_one hMd hY_sa fun t ↦ ?_
  let κ (d : ℕ) (ω : Ω) : WithTop ℝ≥0 := min (t : WithTop ℝ≥0) (τd d ω)
  have hκ (d : ℕ) : IsStoppingTime ℱ (κ d) := (isStoppingTime_const ℱ t).min (hτ.dyadicCeilTime d)
  have hκ_ae (d : ℕ) : P[M t | (hκ d).measurableSpace] =ᵐ[P] stoppedProcess M (τd d) t := by
    rw [stoppedProcess_eq_stoppedValue]
    exact (hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hκ d)
      (fun _ ↦ min_le_left _ _)
      (((countable_singleton (t : WithTop ℝ≥0)).mono range_const_subset).range_min
        (countable_range_dyadicCeilTime τ d))).symm
  have hUI : UniformIntegrable (fun d ↦ stoppedProcess M (τd d) t) 1 P :=
    ((hM.integrable t).uniformIntegrable_condExp (fun d ↦ (hκ d).measurableSpace_le)).ae_eq hκ_ae
  have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun d ↦ stoppedProcess M (τd d) t ω) atTop
      (𝓝 (stoppedProcess M τ t ω)) :=
    .of_forall fun ω ↦ tendsto_stoppedProcess_dyadicCeilTime M τ t ω
      (hc ω).continuousAt.continuousWithinAt
  exact tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun d ↦ ((hMd d).stronglyAdapted t).mono (ℱ.le t) |>.aestronglyMeasurable)
    (hUI.memLp_of_ae_tendsto hlim_ae) hUI.1 hlim_ae

end MeasureTheory.Martingale

namespace TauCeti.Probability

/-- Pushing `timeMeasure T` forward along `(↑) : ℝ≥0 → ℝ` yields Lebesgue measure restricted to
`(0, T]`. -/
theorem map_coe_timeMeasure (T : ℝ≥0) :
    Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure T) = volume.restrict (Set.Ioc 0 (T : ℝ)) := by
  have hsub : Set.Ioc (0 : ℝ) T ⊆ Set.range ((↑) : ℝ≥0 → ℝ) := fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
  rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
    Measure.restrict_restrict NNReal.isClosedEmbedding_coe.isClosed_range.measurableSet,
    Set.inter_eq_right.mpr hsub]

end TauCeti.Probability

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section DoobMaximal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {H : ℝ≥0 → Ω → ℝ}

/-- The running maximum of `|hW.itoIntegral H|` over `[0, T]` belongs to `L²(P)`. -/
theorem memLp_sSup_abs_itoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Set.Icc 0 T)) 2 P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (hW.martingale_itoIntegral hc hH).memLp_sSup_abs_Icc
    (hW.ae_continuous_itoIntegral hc hH) T (hW.memLp_itoIntegral hc hH T)

/-- **Doob `L²` maximal inequality for the Brownian Itô integral.** -/
theorem integral_sq_sSup_abs_itoIntegral_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) :
    ∫ ω, (sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Set.Icc 0 T)) ^ 2 ∂P ≤
      4 * ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [← hW.integral_sq_itoIntegral hc hH T]
  exact (hW.martingale_itoIntegral hc hH).integral_sq_sSup_abs_Icc_le
    (hW.ae_continuous_itoIntegral hc hH) T (hW.memLp_itoIntegral hc hH T)

end DoobMaximal

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### Domain-authentic positive and negative witnesses -/

namespace ProbabilityTheory

private lemma exists_wiener_model :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsFilteredPreBrownianReal ℱ W P ∧
      (∀ ω, Continuous (fun t ↦ W t ω)) ∧ W 0 = 0 := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    Filtration.natural gluedWienerProcess hm, gluedWienerProcess,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm,
    continuous_gluedWienerProcess, funext gluedWienerProcess_zero⟩

/-- **Positive witness**: on a nontrivial Wiener probability space, `H t _ = t` is
`BrownianIntegrable` and its Itô integral `I` satisfies `∫ ω, (I 1 ω) ^ 2 ∂P = 1 / 3`. -/
theorem exists_isBrownianItoIntegral_sq_eq_one_third :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W H I : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsFilteredPreBrownianReal ℱ W P ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      BrownianIntegrable ℱ P H ∧ IsBrownianItoIntegral ℱ W P H I ∧
      ∫ ω, (I 1 ω) ^ 2 ∂P = 1 / 3 := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hnt, hW, hcW, -⟩ := exists_wiener_model
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hcW
  let H : ℝ≥0 → Ω → ℝ := fun t _ ↦ (t : ℝ)
  have hHp : IsStronglyPredictable ℱ H :=
    (NNReal.continuous_coe.measurable.comp ℱ.measurable_fst_predictable).stronglyMeasurable
  have hH : BrownianIntegrable ℱ P H := ⟨hHp, fun T ↦ by
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    refine (memLp_two_iff_integrable_sq
      (hHp.mono ℱ.predictable_le_prod).aestronglyMeasurable).mpr ?_
    rw [show (fun p : ℝ≥0 × Ω ↦ Function.uncurry H p ^ 2) = fun p ↦ ((p.1 : ℝ) ^ 2) * 1 by
      ext ⟨t, ω⟩; simp [H]]
    have ht_int : Integrable ((fun x : ℝ ↦ x ^ 2) ∘ ((↑) : ℝ≥0 → ℝ)) (timeMeasure T) := by
      rw [← NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff,
        map_coe_timeMeasure]
      exact (continuous_pow 2).integrableOn_Ioc
    exact Integrable.mul_prod ht_int (integrable_const 1)⟩
  refine ⟨Ω, mΩ, P, hP, ℱ, W, H, hW.itoIntegral H, hnt, hW, hcW, hH,
    hW.isBrownianItoIntegral_itoIntegral hc hH, ?_⟩
  have hint_t : ∫ t : ℝ≥0, (t : ℝ) ^ 2 ∂timeMeasure 1 = ∫ x in Set.Ioc 0 (1 : ℝ), x ^ 2 := by
    rw [← NNReal.coe_one, ← map_coe_timeMeasure 1,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  rw [hW.integral_sq_itoIntegral hc hH 1,
    show (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) = fun p ↦ ((p.1 : ℝ) ^ 2) * (1 : ℝ) by ext p; simp [H],
    integral_prod_mul (f := fun t : ℝ≥0 ↦ (t : ℝ) ^ 2) (g := fun _ : Ω ↦ (1 : ℝ)),
    integral_const, probReal_univ, smul_eq_mul, mul_one, hint_t,
    ← intervalIntegral.integral_of_le zero_le_one]
  norm_num [integral_pow]

/-- **Negative witness**: `0` fails `IsBrownianItoIntegral ℱ W P 1 0`. -/
theorem exists_not_isBrownianItoIntegral :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W H I : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsFilteredPreBrownianReal ℱ W P ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      BrownianIntegrable ℱ P H ∧ ¬ IsBrownianItoIntegral ℱ W P H I := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hnt, hW, hcW, hW0⟩ := exists_wiener_model
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hcW
  have h1 : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  refine ⟨Ω, mΩ, P, hP, ℱ, W, 1, 0, hnt, hW, hcW, h1, fun h0 ↦ ?_⟩
  have hae1 := ((hW.indist_of_isBrownianItoIntegral hc h1 h0).trans
    (hW.itoIntegral_one_indist hc)).ae_eq_eval 1
  have hc0 : (fun ω ↦ (W 1 ω - 0) ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hae1] with ω hω; simp [← hω]
  have hvar0 : ∫ ω, (W 1 ω - 0) ^ 2 ∂P = 0 := by rw [integral_congr_ae hc0]; simp
  have hvar1 : ∫ ω, (W 1 ω - W 0 ω) ^ 2 ∂P = 1 := by
    simpa using hW.toIsPreBrownianReal.integral_sq_sub_of_le (zero_le : (0 : ℝ≥0) ≤ 1)
  rw [hW0] at hvar1; simp only [Pi.zero_apply] at hvar1; linarith

/-- **Negative witness for `BrownianIntegrable`**: `H t _ = (t : ℝ)⁻¹` is `IsStronglyPredictable`
on `(ℝ, gaussianReal 0 1)` but fails `BrownianIntegrable`. -/
theorem exists_isStronglyPredictable_not_brownianIntegrable :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsStronglyPredictable ℱ H ∧ ¬ BrownianIntegrable ℱ P H := by
  let mℝ : MeasurableSpace ℝ := inferInstance
  let P : @Measure ℝ mℝ := gaussianReal 0 1
  let ℱ : Filtration ℝ≥0 mℝ := ⟨fun _ ↦ mℝ, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  refine ⟨ℝ, mℝ, P, inferInstance, ℱ, fun t _ ↦ (t : ℝ)⁻¹, inferInstance,
    (NNReal.continuous_coe.measurable.inv.comp ℱ.measurable_fst_predictable).stronglyMeasurable,
    fun hbi ↦ ?_⟩
  have hsec := (integrable_prod_iff (by fun_prop : AEStronglyMeasurable
    (fun p : ℝ≥0 × ℝ ↦ ((p.1 : ℝ)⁻¹) ^ 2) ((timeMeasure 1).prod P))).mp
    (hbi.memLp_timeMeasure 1).integrable_sq
  have hsec2 := hsec.2
  rw [show (fun t : ℝ≥0 ↦ ∫ _ : ℝ, ‖((t : ℝ)⁻¹) ^ 2‖ ∂P) =
    (fun x : ℝ ↦ x⁻¹ ^ 2) ∘ ((↑) : ℝ≥0 → ℝ) by
    ext t; rw [Function.comp_apply, integral_const, probReal_univ, smul_eq_mul, one_mul,
      Real.norm_of_nonneg (sq_nonneg _)]] at hsec2
  have hint_real : IntegrableOn (fun x : ℝ ↦ x⁻¹ ^ 2) (Ioc 0 1) volume := by
    rwa [IntegrableOn, ← NNReal.coe_one, ← map_coe_timeMeasure 1,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff]
  have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Ioo 0 1) volume :=
    (hint_real.mono_set Ioo_subset_Ioc_self).congr_fun
      (fun x _ ↦ by
        dsimp only; rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
          zpow_neg, zpow_two, ← sq, inv_pow])
      measurableSet_Ioo
  linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hrpow]

end ProbabilityTheory

end
end
