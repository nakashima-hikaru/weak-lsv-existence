module

public import Mathlib.Probability.Process.Kolmogorov
public import TauCeti.Probability.BrownianMotion.Filtered

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.BrownianMotion.RunningMaximum
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Kolmogorov Increment Moments, Strong Law at Infinity, and Time Inversion for Brownian Motion

This module develops arbitrary-even-order Kolmogorov continuity moments, the strong law of large
numbers at infinity, and time-inversion invariance for real Brownian motion on `[0, ∞)`:

1. **Arbitrary-order Kolmogorov moments**: exact even increment moments
   `E[(W_t - W_s)^{2n}] = (2n - 1)!! |t - s|^n` and exact `edist` Lebesgue moments verifying
   `IsKolmogorovProcess` with exponents `(2n, n)` and sharp constant `(2n - 1)!!` for every
   `n ≥ 1`.
2. **Strong law of large numbers at infinity**: `W_t / t → 0` almost surely as `t → ∞` for any
   filtered pre-Brownian motion with almost surely continuous paths (and hence for any Brownian
   motion with strongly measurable coordinates), proved via Doob's continuous-time maximal
   inequality on `W_t^4` and Borel–Cantelli.
3. **Time inversion**: canonical definition `timeInvertedProcess W` (`t ↦ t W_{1/t}`) with
   basic API and invariance of both `IsPreBrownianReal` and `IsBrownianReal`.

## Main declarations

* `ProbabilityTheory.IsPreBrownianReal.integral_sub_pow_two_mul`,
  `ProbabilityTheory.IsPreBrownianReal.lintegral_edist_pow_two_mul`,
  `ProbabilityTheory.IsPreBrownianReal.isKolmogorovProcess_pow_two_mul`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.ae_tendsto_div_atTop_zero`,
  `ProbabilityTheory.IsBrownianReal.ae_tendsto_div_atTop_zero`.
* `ProbabilityTheory.timeInvertedProcess`, `ProbabilityTheory.timeInvertedProcess_def`,
  `ProbabilityTheory.timeInvertedProcess_zero`, `ProbabilityTheory.timeInvertedProcess_of_pos`,
  `ProbabilityTheory.measurable_timeInvertedProcess`,
  `ProbabilityTheory.IsPreBrownianReal.timeInvertedProcess`,
  `ProbabilityTheory.IsBrownianReal.timeInvertedProcess`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

/-! ### 1. Kolmogorov Increment Moments -/

namespace ProbabilityTheory

section KolmogorovMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- **Exact even increment moments of pre-Brownian motion**: for every `n : ℕ` and `s, t : ℝ≥0`,
`E[(W_t - W_s)^{2n}] = (2n - 1)!! |t - s|^n`. -/
theorem IsPreBrownianReal.integral_sub_pow_two_mul (hW : IsPreBrownianReal W P)
    (s t : ℝ≥0) (n : ℕ) :
    ∫ ω, (W t ω - W s ω) ^ (2 * n) ∂P =
      ((2 * n - 1).doubleFactorial : ℝ) * |(t : ℝ) - (s : ℝ)| ^ n := by
  have hlaw := hW.hasLaw_sub t s
  have hint := hlaw.integral_comp (f := fun x : ℝ ↦ (x - 0) ^ (2 * n)) (by fun_prop)
  simp only [Function.comp_apply, Pi.sub_apply, sub_zero] at hint
  rw [hint]
  have hg := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 (nndist t.1 s.1) n
  simp only [sub_zero] at hg
  rw [hg, coe_nndist, Real.dist_eq]
  exact mul_comm _ _

/-- **Exact extended-distance `2n`-th Lebesgue moment** of pre-Brownian increments:
`∫⁻ ω, edist (W s ω) (W t ω) ^ (2n) ∂P = (2n - 1)!! * edist s t ^ n`. -/
theorem IsPreBrownianReal.lintegral_edist_pow_two_mul (hW : IsPreBrownianReal W P)
    (s t : ℝ≥0) (n : ℕ) :
    ∫⁻ ω, edist (W s ω) (W t ω) ^ (2 * n : ℝ) ∂P =
      ((2 * n - 1).doubleFactorial : ℝ≥0∞) * edist s t ^ (n : ℝ) := by
  have hnonneg : ∀ ω, 0 ≤ (W t ω - W s ω) ^ (2 * n) := fun ω ↦ by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
  have hint_fn : Integrable (fun ω ↦ (W t ω - W s ω) ^ (2 * n)) P :=
    (hW.hasLaw_sub t s).integrable_fun_comp
      (TauCeti.integrable_pow_gaussianReal 0 (nndist t.1 s.1) (2 * n))
  have hed : ∀ ω, edist (W s ω) (W t ω) ^ (2 * n : ℝ) =
      ENNReal.ofReal ((W t ω - W s ω) ^ (2 * n)) := fun ω ↦ by
    have hexp : (2 * n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; rfl
    rw [edist_dist, Real.dist_eq, abs_sub_comm, hexp, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _), pow_mul, sq_abs, ← pow_mul]
  simp_rw [hed]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_fn (Eventually.of_forall hnonneg),
    hW.integral_sub_pow_two_mul s t n,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  congr 1
  rw [edist_dist, NNReal.dist_eq, abs_sub_comm, ENNReal.rpow_natCast,
    ENNReal.ofReal_pow (abs_nonneg _)]

/-- **Arbitrary-even-order Kolmogorov continuity condition for pre-Brownian motion**: if every
coordinate `W t` is measurable and `0 < n`, then `W` satisfies `IsKolmogorovProcess` with exponents
`p = 2n`, `q = n`, and sharp constant `(2n - 1)!!`. -/
theorem IsPreBrownianReal.isKolmogorovProcess_pow_two_mul (hW : IsPreBrownianReal W P)
    (hmeas : ∀ t, Measurable (W t)) {n : ℕ} (hn : 0 < n) :
    IsKolmogorovProcess W P (2 * n : ℝ) (n : ℝ) ((2 * n - 1).doubleFactorial : ℝ≥0) := by
  refine IsKolmogorovProcess.mk_of_secondCountableTopology hmeas (fun s t ↦ ?_)
    (by positivity) (by positivity)
  rw [hW.lintegral_edist_pow_two_mul s t n]
  exact le_of_eq (by push_cast; rfl)

end KolmogorovMoments

end ProbabilityTheory

/-! ### 2. Strong Law of Large Numbers at Infinity -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma submartingale_pow_four (hW : IsFilteredPreBrownianReal ℱ W P) :
    Submartingale (fun t ω ↦ W t ω ^ 4) ℱ P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hM := hW.martingale
  have hint4 : ∀ t, Integrable (fun ω ↦ W t ω ^ 4) P := fun t ↦
    (hW.hasLaw_eval t).integrable_fun_comp (TauCeti.integrable_pow_gaussianReal 0 t 4)
  refine ⟨fun t ↦ (hM.stronglyAdapted t).pow 4, fun s t hst ↦ ?_, hint4⟩
  have hcvx : ConvexOn ℝ univ (fun x : ℝ ↦ x ^ 4) := Even.convexOn_pow ⟨2, rfl⟩
  have hj := hcvx.map_condExp_le_univ (ℱ.le s) (continuous_pow 4).lowerSemicontinuous
    (hM.integrable t) (hint4 t)
  filter_upwards [hj, hM.condExp_ae_eq hst] with ω h₁ h₂
  dsimp only [Function.comp_apply] at h₁
  rw [h₂] at h₁
  exact h₁

/-- **Strong law of large numbers at infinity for filtered Brownian motion**: if `W` is a
pre-Brownian motion relative to `ℱ` with `P`-almost surely continuous paths, then `W_t / t → 0`
as `t → ∞` for `P`-almost every `ω`. -/
theorem ae_tendsto_div_atTop_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ W t ω / (t : ℝ)) atTop (𝓝 0) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hsub := submartingale_pow_four hW
  have hbound_eps : ∀ (q : ℚ), 0 < q →
      ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, ∀ u : ℝ≥0, u ≤ (2 : ℝ≥0) ^ (k + 1) →
        |W u ω| ≤ (q : ℝ) * (2 : ℝ) ^ k := by
    intro q hq
    have hq_pos : 0 < (q : ℝ) := Rat.cast_pos.mpr hq
    let A : ℕ → Set Ω := fun k ↦
      {ω | ∃ u ≤ (2 : ℝ≥0) ^ (k + 1), ((q : ℝ) * (2 : ℝ) ^ k) ^ 4 < W u ω ^ 4}
    have hsum : ∑' k : ℕ, P (A k) ≠ ∞ := by
      have hle : ∀ k : ℕ, P (A k) ≤ ENNReal.ofReal (12 / (q : ℝ) ^ 4) * ((4 : ℝ≥0∞)⁻¹) ^ k := by
        intro k
        let ε : ℝ≥0 := ⟨((q : ℝ) * (2 : ℝ) ^ k) ^ 4, by positivity⟩
        have hε_coe : (ε : ℝ) = ((q : ℝ) * (2 : ℝ) ^ k) ^ 4 := rfl
        have hε_pos : 0 < (ε : ℝ) := by rw [hε_coe]; positivity
        have hε_ne : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε_pos.ne'
        have hrc : ∀ᵐ ω ∂P, ∀ t < (2 : ℝ≥0) ^ (k + 1),
            ContinuousWithinAt (fun u ↦ W u ω ^ 4) (Ioi t) t := by
          filter_upwards [hcont] with ω hω t _
          exact ((hω.pow 4).continuousAt).continuousWithinAt
        have hdoob := hsub.mul_measure_exists_le_lt_le
          (fun _ _ ↦ by positivity) hrc ε
        have hint4 : ∫ ω, W ((2 : ℝ≥0) ^ (k + 1)) ω ^ 4 ∂P =
            3 * (((2 : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ) ^ 2 := by
          have hm4 := hW.toIsPreBrownianReal.integral_sub_pow_two_mul 0 ((2 : ℝ≥0) ^ (k + 1)) 2
          have h0 : ∀ᵐ ω ∂P, (W ((2 : ℝ≥0) ^ (k + 1)) ω - W 0 ω) ^ 4 =
              W ((2 : ℝ≥0) ^ (k + 1)) ω ^ 4 := by
            filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω0
            simp [hω0]
          rw [← integral_congr_ae h0]
          have h3 : ((2 * 2 - 1).doubleFactorial : ℝ) = 3 := by norm_num [Nat.doubleFactorial]
          simpa [h3] using hm4
        rw [hint4] at hdoob
        have halg : 3 * (((2 : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ) ^ 2 / (ε : ℝ) =
            12 / (q : ℝ) ^ 4 * (4⁻¹ : ℝ) ^ k := by
          rw [hε_coe]
          push_cast
          rw [pow_succ, mul_pow, ← pow_mul, ← pow_mul, inv_pow]
          have h4k : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
          rw [h4k]
          field_simp [hq_pos.ne']
          ring
        have hdiv : P (A k) ≤ ENNReal.ofReal (3 * (((2 : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ) ^ 2) / ε := by
          rw [ENNReal.le_div_iff_mul_le (.inl hε_ne) (.inl ENNReal.coe_ne_top), mul_comm]
          exact hdoob
        refine hdiv.trans ?_
        rw [← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_div_of_pos hε_pos, halg,
          ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_ofNat]
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
      rw [ENNReal.tsum_mul_left]
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
      rw [ENNReal.tsum_geometric]
      have hsub4 : (1 : ℝ≥0∞) - 4⁻¹ ≠ 0 := by
        intro h
        have hc := tsub_eq_zero_iff_le.mp h
        norm_num at hc
      exact ENNReal.inv_ne_top.mpr hsub4
    have hbc := measure_limsup_atTop_eq_zero hsum
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) hbc
    rw [mem_ofPred_eq, not_eventually] at hω
    rw [mem_limsup_iff_frequently_mem]
    refine hω.mono fun k hk ↦ ?_
    push Not at hk
    obtain ⟨u, hu, hlt⟩ := hk
    refine ⟨u, hu, ?_⟩
    have hp4 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0)
    have habs4 : |W u ω| ^ 4 = W u ω ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    rwa [habs4] at hp4
  have hall : ∀ᵐ ω ∂P, ∀ (q : ℚ), 0 < q → ∀ᶠ k : ℕ in atTop,
      ∀ u : ℝ≥0, u ≤ (2 : ℝ≥0) ^ (k + 1) → |W u ω| ≤ (q : ℝ) * (2 : ℝ) ^ k :=
    ae_all_iff.mpr fun q ↦ by
      by_cases hq : 0 < q
      · exact (hbound_eps q hq).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ hq' ↦ absurd hq' hq
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hω q (Rat.cast_pos.mp hq0))
  refine ⟨(2 : ℝ≥0) ^ K, fun u hu ↦ ?_⟩
  have hu_pos : (0 : ℝ) < u := by
    have h2pos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ K := by positivity
    exact_mod_cast h2pos.trans_le hu
  let k : ℕ := Nat.log 2 ⌊(u : ℝ)⌋₊
  have h1 : (1 : ℝ) ≤ (u : ℝ) := by
    have h1le : (1 : ℝ≥0) ≤ (2 : ℝ≥0) ^ K := one_le_pow₀ (by norm_num)
    exact_mod_cast h1le.trans hu
  have hfl_pos : 0 < ⌊(u : ℝ)⌋₊ := Nat.floor_pos.mpr h1
  have hk_ge : K ≤ k := by
    have h2K : 2 ^ K ≤ ⌊(u : ℝ)⌋₊ := Nat.le_floor (by exact_mod_cast hu)
    exact (Nat.le_log_iff_pow_le (by norm_num) hfl_pos.ne').mpr h2K
  have hu_lower : ((2 : ℝ) ^ k) ≤ (u : ℝ) := by
    have hpow_le : 2 ^ k ≤ ⌊(u : ℝ)⌋₊ := Nat.pow_log_le_self 2 hfl_pos.ne'
    exact (by exact_mod_cast hpow_le : (2 : ℝ) ^ k ≤ (⌊(u : ℝ)⌋₊ : ℝ)).trans
      (Nat.floor_le hu_pos.le)
  have hu_upper : u ≤ (2 : ℝ≥0) ^ (k + 1) := by
    rw [← NNReal.coe_le_coe]
    have hlt_pow : ⌊(u : ℝ)⌋₊ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hle1 : (⌊(u : ℝ)⌋₊ : ℝ) + 1 ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hlt_pow
    have hlt_fl : (u : ℝ) < (⌊(u : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    exact (hlt_fl.le.trans hle1).trans_eq (by push_cast; rfl)
  have hWu := hK k hk_ge u hu_upper
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hu_pos, div_lt_iff₀ hu_pos]
  calc |W u ω| ≤ (q : ℝ) * (2 : ℝ) ^ k := hWu
    _ ≤ (q : ℝ) * (u : ℝ) := mul_le_mul_of_nonneg_left hu_lower hq0.le
    _ < ε * (u : ℝ) := mul_lt_mul_of_pos_right hqε hu_pos

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### 3. Time Inversion of Brownian Motion -/

namespace ProbabilityTheory

section TimeInversion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- **Strong law of large numbers at infinity for Brownian motion**: if `W` is a Brownian motion
under `P` with strongly measurable coordinate evaluations, then `W_t / t → 0` as `t → ∞` almost
surely. -/
theorem IsBrownianReal.ae_tendsto_div_atTop_zero (hW : IsBrownianReal W P)
    (hmeas : ∀ t, StronglyMeasurable (W t)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ W t ω / (t : ℝ)) atTop (𝓝 0) :=
  (hW.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hmeas).ae_tendsto_div_atTop_zero
    hW.cont

/-- **Time-inverted process** `t ↦ t * W (1 / t)` on `[0, ∞)`, vanishing identically at `t = 0`. -/
noncomputable def timeInvertedProcess (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (t : ℝ) * W (1 / t) ω

/-- Definitional unfolding of `timeInvertedProcess`. -/
theorem timeInvertedProcess_def (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    timeInvertedProcess W t ω = (t : ℝ) * W (1 / t) ω := rfl

/-- At `t = 0`, `timeInvertedProcess W 0` vanishes identically. -/
@[simp, grind =]
theorem timeInvertedProcess_zero (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    timeInvertedProcess W 0 ω = 0 := by
  simp [timeInvertedProcess_def]

/-- For `t > 0`, `timeInvertedProcess W t ω` equals `W (1 / t) ω / (1 / t : ℝ)`. -/
theorem timeInvertedProcess_of_pos (W : ℝ≥0 → Ω → ℝ) {t : ℝ≥0} (ht : 0 < t) (ω : Ω) :
    timeInvertedProcess W t ω = W (1 / t) ω / ((1 / t : ℝ≥0) : ℝ) := by
  have ht_ne : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr ht.ne'
  rw [timeInvertedProcess_def]
  push_cast
  field_simp [ht_ne]

/-- Borel measurability of `timeInvertedProcess W t` from measurability of `W (1 / t)`. -/
@[fun_prop]
theorem measurable_timeInvertedProcess (hmeas : ∀ t, Measurable (W t)) (t : ℝ≥0) :
    Measurable (timeInvertedProcess W t) :=
  (hmeas (1 / t)).const_mul (t : ℝ)

/-- Time inversion preserves the pre-Brownian property (`IsPreBrownianReal`). -/
theorem IsPreBrownianReal.timeInvertedProcess (hW : IsPreBrownianReal W P) :
    IsPreBrownianReal (ProbabilityTheory.timeInvertedProcess W) P :=
  hW.inv

/-- **Time-inverted Brownian motion**: if `W` is a Brownian motion under `P` with strongly
measurable coordinate evaluations, then `timeInvertedProcess W` is also a Brownian motion under
`P` (including almost-sure path continuity at `t = 0`). -/
theorem IsBrownianReal.timeInvertedProcess (hW : IsBrownianReal W P)
    (hmeas : ∀ t, StronglyMeasurable (W t)) :
    IsBrownianReal (ProbabilityTheory.timeInvertedProcess W) P where
  toIsPreBrownianReal := hW.toIsPreBrownianReal.timeInvertedProcess
  cont := by
    filter_upwards [hW.cont, hW.ae_tendsto_div_atTop_zero hmeas] with ω hcont hslln
    rw [continuous_iff_continuousAt]
    intro t
    rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t) with rfl | ht
    · have h_inv_atTop : Tendsto (fun s : ℝ≥0 ↦ (1 / s : ℝ≥0)) (𝓝[>] 0) atTop :=
        tendsto_inv_nhdsGT_zero.congr fun s ↦ (one_div s).symm
      have hcwa : ContinuousWithinAt (fun s ↦ ProbabilityTheory.timeInvertedProcess W s ω)
          (Ioi 0) 0 := by
        rw [ContinuousWithinAt, timeInvertedProcess_zero]
        refine (hslln.comp h_inv_atTop).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (timeInvertedProcess_of_pos W hs ω).symm
      rw [continuousWithinAt_Ioi_iff_Ici] at hcwa
      have h_ici : Ici (0 : ℝ≥0) = univ := eq_univ_of_forall fun s ↦ mem_Ici.mpr s.2
      rwa [h_ici, continuousWithinAt_univ] at hcwa
    · have h1div : ContinuousAt (fun s : ℝ≥0 ↦ (1 / s : ℝ≥0)) t :=
        (continuousAt_inv₀ ht.ne').congr (Eventually.of_forall fun s ↦ (one_div s).symm)
      exact NNReal.continuous_coe.continuousAt.mul ((hcont.continuousAt).comp h1div)

end TimeInversion

end ProbabilityTheory
