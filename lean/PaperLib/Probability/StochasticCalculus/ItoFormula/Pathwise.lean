module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.PartitionSums
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Algebra.BigOperators.Fin

/-!
# Föllmer's Pathwise Quadratic Variation and Pathwise Itô Calculus

Purely deterministic pathwise quadratic-variation calculus on compact real intervals `[a, b]`
following Hans Föllmer:

1. **Pathwise quadratic variation (`HasPathwiseQuadVarAlong`)**: convergence of left-weighted
   squared-increment sums against continuous test integrands to `∫ s in Ioc a b, h s ∂V.measure`,
   total quadratic variation convergence, and the prefix-sum criterion
   `hasPathwiseQuadVarAlong_of_tendsto_prefix_sum`.
2. **Spatial and space-time Föllmer–Itô formulas**: convergence of spatial Riemann–Itô sums for
   `C²(ℝ × ℝ)` and `C²(ℝ)` functions (`HasPathwiseQuadVarAlong.tendsto_spacetime_ito`,
   `HasPathwiseQuadVarAlong.tendsto_leftItoSum_comp`), together with the linear-clock
   `StieltjesFunction.id` specialization `HasPathwiseQuadVarAlong.tendsto_leftItoSum_comp_id`.
3. **Bounded-variation vanishing and perturbation invariance**: vanishing of quadratic variation
   and cross-covariation for continuous bounded-variation trajectories
   (`tendsto_covariationSum_self_of_boundedVariationOn`,
   `tendsto_covariationSum_of_boundedVariationOn_right`) and invariance of
   `HasPathwiseQuadVarAlong` under adding a continuous bounded-variation drift
   (`HasPathwiseQuadVarAlong.add_of_boundedVariationOn`).

## Main declarations

* `ProbabilityTheory.HasPathwiseQuadVarAlong`, `ProbabilityTheory.hasPathwiseQuadVarAlong_iff`,
  `ProbabilityTheory.HasPathwiseQuadVarAlong.tendsto_covariationSum_self`,
  `ProbabilityTheory.hasPathwiseQuadVarAlong_of_tendsto_prefix_sum`.
* `ProbabilityTheory.HasPathwiseQuadVarAlong.tendsto_spacetime_ito`,
  `ProbabilityTheory.HasPathwiseQuadVarAlong.tendsto_leftItoSum_comp`,
  `ProbabilityTheory.HasPathwiseQuadVarAlong.tendsto_leftItoSum_comp_id`.
* `ProbabilityTheory.tendsto_covariationSum_self_of_boundedVariationOn`,
  `ProbabilityTheory.tendsto_covariationSum_of_boundedVariationOn_right`,
  `ProbabilityTheory.HasPathwiseQuadVarAlong.add_of_boundedVariationOn`.
-/

public section

open Filter MeasureTheory Set Finset
open scoped Topology

namespace ProbabilityTheory

/-! ### Föllmer's pathwise quadratic variation and pathwise Itô calculus -/

section PathwiseCalculus

/-- Föllmer's pathwise quadratic variation predicate `HasPathwiseQuadVarAlong X V a b l τ`:
`X` and the cumulative Stieltjes function `V` are continuous on `[a, b]`, `τ` is a family of
monotone partitions of `[a, b]` with mesh tending to `0` along `l`, and for every continuous test
integrand `h` on `[a, b]` the left-weighted squared-increment sums converge along `l` to the
Lebesgue–Stieltjes integral `∫ s in Ioc a b, h s ∂V.measure`. -/
def HasPathwiseQuadVarAlong (X : ℝ → ℝ) (V : StieltjesFunction ℝ) (a b : ℝ)
    {κ : Type*} (l : Filter κ) {N : κ → ℕ} (τ : ∀ k, Fin (N k + 1) → ℝ) : Prop :=
  ContinuousOn X (Icc a b) ∧ ContinuousOn V (Icc a b) ∧
    ((∀ k, Monotone (τ k)) ∧ (∀ k, τ k 0 = a) ∧ (∀ k, τ k (Fin.last (N k)) = b)) ∧
    (∃ δ : κ → ℝ, (∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k) ∧
      Tendsto δ l (𝓝 0)) ∧
    ∀ h : ℝ → ℝ, ContinuousOn h (Icc a b) →
      Tendsto (fun k ↦ ∑ i : Fin (N k), h (τ k i.castSucc) *
        (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2)
        l (𝓝 (∫ s in Ioc a b, h s ∂V.measure))

/-- Definitional `↔` characterization of `HasPathwiseQuadVarAlong`. -/
@[simp, grind =]
theorem hasPathwiseQuadVarAlong_iff {X : ℝ → ℝ} {V : StieltjesFunction ℝ} {a b : ℝ}
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ} :
    HasPathwiseQuadVarAlong X V a b l τ ↔
      ContinuousOn X (Icc a b) ∧ ContinuousOn V (Icc a b) ∧
        ((∀ k, Monotone (τ k)) ∧ (∀ k, τ k 0 = a) ∧ (∀ k, τ k (Fin.last (N k)) = b)) ∧
        (∃ δ : κ → ℝ, (∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k) ∧
          Tendsto δ l (𝓝 0)) ∧
        ∀ h : ℝ → ℝ, ContinuousOn h (Icc a b) →
          Tendsto (fun k ↦ ∑ i : Fin (N k), h (τ k i.castSucc) *
            (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2)
            l (𝓝 (∫ s in Ioc a b, h s ∂V.measure)) := by rfl

/-- Total quadratic variation convergence `covariationSum X X (τ k) → V b - V a`. -/
theorem HasPathwiseQuadVarAlong.tendsto_covariationSum_self
    {X : ℝ → ℝ} {V : StieltjesFunction ℝ} {a b : ℝ} {κ : Type*} {l : Filter κ}
    {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hX : HasPathwiseQuadVarAlong X V a b l τ) (hab : a ≤ b) :
    Tendsto (fun k ↦ covariationSum X X (τ k)) l (𝓝 (V b - V a)) := by
  have : IsFiniteMeasure (V.measure.restrict (Ioc a b)) :=
    ⟨by simp [StieltjesFunction.measure_Ioc]⟩
  have h1 := hX.2.2.2.2 (fun _ ↦ 1) continuousOn_const
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    StieltjesFunction.measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (V.mono hab))] at h1
  simpa only [one_mul, ← covariationSum_self] using h1

private lemma abs_sum_castSucc_Ioc_sub_prefix {N : ℕ} {τ : Fin (N + 1) → ℝ} (hτ : Monotone τ)
    {s t : ℝ} (hst : s ≤ t) {w : Fin N → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ B) :
    |(∑ i : Fin N, if τ i.castSucc ∈ Ioc s t then w i else 0) -
      ((∑ i : Fin N, if τ i.succ ≤ t then w i else 0) -
        (∑ i : Fin N, if τ i.succ ≤ s then w i else 0))| ≤ B := by
  have hp : (∑ i : Fin N, if τ i.succ ≤ t then w i else 0) -
      (∑ i : Fin N, if τ i.succ ≤ s then w i else 0) =
      ∑ i : Fin N, if s < τ i.succ ∧ τ i.succ ≤ t then w i else 0 := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : τ i.succ ≤ s
    · simp [h1, h1.trans hst]
    · by_cases h2 : τ i.succ ≤ t <;> simp [h1, h2, lt_of_not_ge h1]
  rw [hp, ← sum_sub_distrib]
  have hterm (i : Fin N) :
      (if τ i.castSucc ∈ Ioc s t then w i else 0) -
        (if s < τ i.succ ∧ τ i.succ ≤ t then w i else 0) =
      (if s < τ i.castSucc ∧ τ i.castSucc ≤ t ∧ t < τ i.succ then w i else 0) -
        (if τ i.castSucc ≤ s ∧ s < τ i.succ ∧ τ i.succ ≤ t then w i else 0) := by
    have hle : τ i.castSucc ≤ τ i.succ := hτ (Fin.castSucc_le_succ i)
    change (if s < τ i.castSucc ∧ τ i.castSucc ≤ t then w i else 0) -
        (if s < τ i.succ ∧ τ i.succ ≤ t then w i else 0) = _
    split_ifs with c1 c2 c3 c4 <;> grind
  simp_rw [hterm, sum_sub_distrib]
  have hA₁_le : (∑ i : Fin N,
      if s < τ i.castSucc ∧ τ i.castSucc ≤ t ∧ t < τ i.succ then w i else 0) ≤ B :=
    (sum_le_sum fun i _ ↦ by
      split_ifs with h₁ h₂; exacts [le_rfl, absurd ⟨h₁.2.1, h₁.2.2⟩ h₂, (hw i).1, le_rfl]).trans
      (sum_straddle_le hτ hB hw t)
  have hA₂_le : (∑ i : Fin N,
      if τ i.castSucc ≤ s ∧ s < τ i.succ ∧ τ i.succ ≤ t then w i else 0) ≤ B :=
    (sum_le_sum fun i _ ↦ by
      split_ifs with h₁ h₂; exacts [le_rfl, absurd ⟨h₁.1, h₁.2.1⟩ h₂, (hw i).1, le_rfl]).trans
      (sum_straddle_le hτ hB hw s)
  refine abs_le.mpr ⟨by linarith [sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
    (by split_ifs; exacts [(hw i).1, le_rfl] : 0 ≤ if s < τ i.castSucc ∧
      τ i.castSucc ≤ t ∧ t < τ i.succ then w i else 0)],
    by linarith [sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      (by split_ifs; exacts [(hw i).1, le_rfl] : 0 ≤ if τ i.castSucc ≤ s ∧
        s < τ i.succ ∧ τ i.succ ≤ t then w i else 0)]⟩

private lemma exists_step_approx_on_Icc {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hh : ContinuousOn h (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (gpt : Fin (m + 1) → ℝ), Monotone gpt ∧ gpt 0 = a ∧ gpt (Fin.last m) = b ∧
      ∀ s ∈ Icc a b, |h s - ((if s = a then h a else 0) +
        ∑ j : Fin m, if s ∈ Ioc (gpt j.castSucc) (gpt j.succ) then h (gpt j.succ) else 0)| ≤ ε := by
  obtain ⟨η, hη, hh_osc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hh) ε hε
  obtain ⟨m, hm_gt⟩ := exists_nat_gt ((b - a) / η)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
    rw [hm0, Nat.cast_zero] at hm_gt; linarith [div_pos (sub_pos.mpr hab) hη]
  let gpt (j : Fin (m + 1)) : ℝ := a + (j : ℝ) * (b - a) / (m : ℝ)
  have hgpt_mono : Monotone gpt := fun j₁ j₂ hj ↦ add_le_add_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj)
      (sub_nonneg.mpr hab.le)) (Nat.cast_nonneg m)) a
  have hgpt_zero : gpt 0 = a := by simp [gpt]
  have hgpt_last : gpt (Fin.last m) = b := by
    have hm_real : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    dsimp only [gpt]; rw [Fin.val_last]; field_simp; ring
  have hgpt_mem (j : Fin (m + 1)) : gpt j ∈ Icc a b :=
    ⟨hgpt_zero ▸ hgpt_mono (Fin.zero_le j), hgpt_last ▸ hgpt_mono (Fin.le_last j)⟩
  refine ⟨m, gpt, hgpt_mono, hgpt_zero, hgpt_last, fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs.1 with has_eq | has_lt
  · have hnot (j : Fin m) : a ∉ Set.Ioc (gpt j.castSucc) (gpt j.succ) := fun hj ↦
      not_lt_of_ge (hgpt_mem j.castSucc).1 hj.1
    rw [has_eq.symm]; simp [hnot, hε.le]
  · have hex_j : ∃ j : Fin m, s ∈ Ioc (gpt j.castSucc) (gpt j.succ) := by
      by_contra hnone; push Not at hnone
      have hle_all : ∀ j : Fin (m + 1), gpt j < s := fun j ↦
        Fin.induction (by simpa [hgpt_zero] using has_lt)
          (fun i ih ↦ lt_of_not_ge fun hge ↦ absurd ⟨ih, hge⟩ (hnone i)) j
      exact not_lt_of_ge hs.2 (hgpt_last ▸ hle_all (Fin.last m))
    obtain ⟨j₀, hj₀⟩ := hex_j
    have huniq (j : Fin m) (hj : s ∈ Ioc (gpt j.castSucc) (gpt j.succ)) : j = j₀ := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hgpt_mono (Fin.succ_le_castSucc_iff.mpr hlt), hj.2, hj₀.1]
      · linarith [hgpt_mono (Fin.succ_le_castSucc_iff.mpr hgt), hj₀.2, hj.1]
    simp only [ne_of_gt has_lt, ↓reduceIte, zero_add]
    rw [sum_eq_single j₀ (fun j _ hj_ne ↦ ite_eq_right_iff.mpr fun hj ↦
        absurd (huniq j hj) hj_ne) (fun hc ↦ absurd (Finset.mem_univ j₀) hc),
      ite_eq_left_iff.mpr fun hc ↦ absurd hj₀ hc]
    have hstep : gpt j₀.succ - gpt j₀.castSucc ≤ η := by
      have hdiff : gpt j₀.succ - gpt j₀.castSucc = (b - a) / (m : ℝ) := by
        dsimp only [gpt]
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
      rw [hdiff, div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]; linarith [(div_lt_iff₀ hη).mp hm_gt]
    have hdist : dist s (gpt j₀.succ) ≤ η := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hj₀.2)]
      exact (sub_le_sub_left hj₀.1.le _).trans hstep
    simpa [Real.dist_eq] using hh_osc s hs _ (hgpt_mem j₀.succ) hdist

private lemma tendsto_sum_stieltjes_of_prefix
    {V : StieltjesFunction ℝ} {a b : ℝ} (hab : a ≤ b)
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = a)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    {w : ∀ k, Fin (N k) → ℝ} (hw_nn : ∀ k i, 0 ≤ w k i)
    (hw_eq : ∀ k i, τ k i.succ = τ k i.castSucc → w k i = 0)
    (hw_osc : ∃ B : κ → ℝ, (∀ k, 0 ≤ B k) ∧ (∀ k i, w k i ≤ B k) ∧ Tendsto B l (𝓝 0))
    (hprefix : ∀ t ∈ Icc a b,
      Tendsto (fun k ↦ ∑ i : Fin (N k), if τ k i.succ ≤ t then w k i else 0) l (𝓝 (V t - V a)))
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc a b)) :
    Tendsto (fun k ↦ ∑ i : Fin (N k), h (τ k i.castSucc) * w k i)
      l (𝓝 (∫ s in Ioc a b, h s ∂V.measure)) := by
  have hmem (k : κ) (j : Fin (N k + 1)) : τ k j ∈ Icc a b :=
    ⟨hτ_zero k ▸ hτ_mono k (Fin.zero_le j), hτ_last k ▸ hτ_mono k (Fin.le_last j)⟩
  obtain ⟨B, hB_nn, hB_bound, hB_lim⟩ := hw_osc
  have hind_lim {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
      Tendsto (fun k ↦ ∑ i : Fin (N k), if τ k i.castSucc ∈ Ioc s t then w k i else 0)
        l (𝓝 (V t - V s)) := by
    have hp_diff : Tendsto (fun k ↦
        (∑ i : Fin (N k), if τ k i.succ ≤ t then w k i else 0) -
        (∑ i : Fin (N k), if τ k i.succ ≤ s then w k i else 0)) l (𝓝 (V t - V s)) := by
      simpa only [sub_sub_sub_cancel_right] using
        (hprefix t ⟨has.trans hst, htb⟩).sub (hprefix s ⟨has, hst.trans htb⟩)
    have herr := tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [Real.norm_eq_abs]
        exact abs_sum_castSucc_Ioc_sub_prefix (hτ_mono k) hst (hB_nn k)
          fun i ↦ ⟨hw_nn k i, hB_bound k i⟩) hB_lim
    simpa using hp_diff.add herr
  have htot_lim : Tendsto (fun k ↦ ∑ i : Fin (N k), w k i) l (𝓝 (V b - V a)) :=
    (hprefix b ⟨hab, le_rfl⟩).congr fun k ↦ sum_congr rfl fun i _ ↦
      ite_eq_left_iff.mpr fun hc ↦ absurd (hτ_last k ▸ hτ_mono k (Fin.le_last i.succ)) hc
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · rw [Set.Ioc_self, Measure.restrict_empty, integral_zero_measure]
    refine tendsto_const_nhds.congr fun k ↦ (sum_eq_zero fun i _ ↦ ?_).symm
    have hconst (j : Fin (N k + 1)) : τ k j = a :=
      le_antisymm (hτ_last k ▸ hτ_mono k (Fin.le_last j)) (hτ_zero k ▸ hτ_mono k (Fin.zero_le j))
    simp [hw_eq k i ((hconst i.succ).trans (hconst i.castSucc).symm)]
  · rw [Metric.tendsto_nhds]; intro ε hε
    let L : ℝ := V b - V a + 1
    have hL_pos : 0 < L := by linarith [V.mono hab]
    obtain ⟨m, gpt, hgpt_mono, hgpt_zero, hgpt_last, hφ_approx_raw⟩ :=
      exists_step_approx_on_Icc hab_lt hh (div_pos hε (by positivity : (0 : ℝ) < 4 * L))
    have hgpt_mem (j : Fin (m + 1)) : gpt j ∈ Icc a b :=
      ⟨hgpt_zero ▸ hgpt_mono (Fin.zero_le j), hgpt_last ▸ hgpt_mono (Fin.le_last j)⟩
    let φ (s : ℝ) : ℝ := (if s = a then h a else 0) +
      ∑ j : Fin m, if s ∈ Ioc (gpt j.castSucc) (gpt j.succ) then h (gpt j.succ) else 0
    have hφ_approx (s : ℝ) (hs : s ∈ Icc a b) : |h s - φ s| ≤ ε / (4 * L) := hφ_approx_raw s hs
    have hatom_a : Tendsto (fun k ↦ ∑ i : Fin (N k),
        if τ k i.castSucc = a then w k i else 0) l (𝓝 0) :=
      squeeze_zero (fun k ↦ sum_nonneg fun i _ ↦ by split_ifs; exacts [hw_nn k i, le_rfl])
        (fun k ↦ (sum_le_sum fun i _ ↦ by
          split_ifs with h1 h2
          · exact le_rfl
          · have heq : τ k i.succ = τ k i.castSucc :=
              (le_antisymm (le_of_not_gt fun hlt ↦ h2 ⟨h1.le, hlt⟩) (hmem k i.succ).1).trans h1.symm
            exact (hw_eq k i heq).le
          · exact hw_nn k i
          · exact le_rfl).trans
          (sum_straddle_le (hτ_mono k) (hB_nn k) (fun i ↦ ⟨hw_nn k i, hB_bound k i⟩) a)) hB_lim
    have hφ_sum_lim : Tendsto (fun k ↦ ∑ i : Fin (N k), φ (τ k i.castSucc) * w k i)
        l (𝓝 (∑ j : Fin m, h (gpt j.succ) * (V (gpt j.succ) - V (gpt j.castSucc)))) := by
      have hrew (k : κ) : (∑ i : Fin (N k), φ (τ k i.castSucc) * w k i) =
          h a * (∑ i : Fin (N k), if τ k i.castSucc = a then w k i else 0) +
          ∑ j : Fin m, h (gpt j.succ) * ∑ i : Fin (N k),
            if τ k i.castSucc ∈ Ioc (gpt j.castSucc) (gpt j.succ) then w k i else 0 := by
        simp only [φ, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_mul]; congr 1
        · rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        · rw [sum_comm]; refine sum_congr rfl fun _ _ ↦ ?_
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      simp_rw [hrew]
      simpa only [mul_zero, zero_add] using
        (hatom_a.const_mul (h a)).add (tendsto_finsetSum univ fun j _ ↦
          (hind_lim (hgpt_mem j.castSucc).1 (hgpt_mono (Fin.castSucc_le_succ j))
            (hgpt_mem j.succ).2).const_mul (h (gpt j.succ)))
    have : IsFiniteMeasure (V.measure.restrict (Ioc a b)) :=
      ⟨by simp [StieltjesFunction.measure_Ioc]⟩
    have hφ_eqOn : EqOn φ (fun s ↦ ∑ j : Fin m,
        (Ioc (gpt j.castSucc) (gpt j.succ)).indicator (fun _ ↦ h (gpt j.succ)) s) (Ioc a b) :=
      fun s hs ↦ by simp only [φ, ne_of_gt hs.1, ↓reduceIte, zero_add, Set.indicator_apply]
    have hφ_int_eq : ∫ s in Ioc a b, φ s ∂V.measure =
        ∑ j : Fin m, h (gpt j.succ) * (V (gpt j.succ) - V (gpt j.castSucc)) := by
      rw [setIntegral_congr_fun measurableSet_Ioc hφ_eqOn,
        integral_finsetSum univ fun j _ ↦
          (integrable_const (h (gpt j.succ))).indicator measurableSet_Ioc]
      refine sum_congr rfl fun j _ ↦ ?_
      have hsub_j : Ioc (gpt j.castSucc) (gpt j.succ) ⊆ Ioc a b := fun s hs ↦
        ⟨(hgpt_mem j.castSucc).1.trans_lt hs.1, hs.2.trans (hgpt_mem j.succ).2⟩
      have : IsFiniteMeasure (V.measure.restrict (Ioc (gpt j.castSucc) (gpt j.succ))) :=
        ⟨by simp [StieltjesFunction.measure_Ioc]⟩
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_self_of_subset_left hsub_j, setIntegral_const, smul_eq_mul, mul_comm,
        Measure.real, StieltjesFunction.measure_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (V.mono (hgpt_mono (Fin.castSucc_le_succ j))))]
    have hφ_meas : IntegrableOn φ (Ioc a b) V.measure :=
      (integrable_finsetSum (univ : Finset (Fin m)) fun j _ ↦
        (integrable_const (h (gpt j.succ))).indicator measurableSet_Ioc).congr
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ (hφ_eqOn hs).symm)
    have hint_diff : |∫ s in Ioc a b, h s ∂V.measure -
        ∑ j : Fin m, h (gpt j.succ) * (V (gpt j.succ) - V (gpt j.castSucc))| ≤ ε / 4 := by
      rw [← hφ_int_eq, ← integral_sub
        ((hh.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self) hφ_meas,
        ← Real.norm_eq_abs]
      refine (norm_setIntegral_le_of_norm_le_const (C := ε / (4 * L))
        (by simp [StieltjesFunction.measure_Ioc]) fun s hs ↦ ?_).trans ?_
      · simpa [Real.norm_eq_abs] using hφ_approx s (Ioc_subset_Icc_self hs)
      · rw [Measure.real, StieltjesFunction.measure_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (V.mono hab))]
        have hV_le : V b - V a ≤ L := by dsimp [L]; linarith
        exact (mul_le_mul_of_nonneg_left hV_le
          (div_nonneg hε.le (by positivity))).trans_eq (by field_simp)
    filter_upwards [htot_lim.eventually (Iio_mem_nhds (show V b - V a < L by dsimp [L]; linarith)),
      hφ_sum_lim.eventually (Metric.ball_mem_nhds
        (∑ j : Fin m, h (gpt j.succ) * (V (gpt j.succ) - V (gpt j.castSucc)))
        (show 0 < ε / 4 by linarith))] with k htot_k hφ_k
    have hdisc_diff : |(∑ i : Fin (N k), h (τ k i.castSucc) * w k i) -
        (∑ i : Fin (N k), φ (τ k i.castSucc) * w k i)| ≤ ε / 4 := by
      rw [← sum_sub_distrib]; simp_rw [← sub_mul]
      have hstep_sum : ∑ i : Fin (N k), |(h (τ k i.castSucc) - φ (τ k i.castSucc)) * w k i| ≤
          ∑ i : Fin (N k), (ε / (4 * L)) * w k i :=
        sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg (hw_nn k i)]
          exact mul_le_mul_of_nonneg_right (hφ_approx _ (hmem k i.castSucc)) (hw_nn k i)
      refine ((abs_sum_le_sum_abs _ _).trans hstep_sum).trans ?_
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (le_of_lt htot_k)
        (div_nonneg hε.le (by positivity))).trans_eq (by field_simp)
    rw [Real.dist_eq] at hφ_k ⊢
    rw [abs_sub_comm (∫ s in Ioc a b, h s ∂V.measure)] at hint_diff
    linarith [abs_sub_le (∑ i : Fin (N k), h (τ k i.castSucc) * w k i)
      (∑ i : Fin (N k), φ (τ k i.castSucc) * w k i) (∫ s in Ioc a b, h s ∂V.measure),
      abs_sub_le (∑ i : Fin (N k), φ (τ k i.castSucc) * w k i)
        (∑ j : Fin m, h (gpt j.succ) * (V (gpt j.succ) - V (gpt j.castSucc)))
        (∫ s in Ioc a b, h s ∂V.measure)]

/-- **Prefix-sum criterion for Föllmer's pathwise quadratic variation**: if `X` and `V` are
continuous on `[a, b]` (`a ≤ b`), `τ` is a vanishing-mesh family of monotone partitions of `[a, b]`,
and for every `t ∈ [a, b]` the prefix quadratic sum `∑_{τ_{i+1} ≤ t} (Δ_i X)²` converges along `l`
to `V t - V a`, then `HasPathwiseQuadVarAlong X V a b l τ` holds. -/
theorem hasPathwiseQuadVarAlong_of_tendsto_prefix_sum
    {X : ℝ → ℝ} {V : StieltjesFunction ℝ} {a b : ℝ} (hab : a ≤ b)
    (hX_cont : ContinuousOn X (Icc a b)) (hV_cont : ContinuousOn V (Icc a b))
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = a)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0))
    (hprefix : ∀ t ∈ Icc a b,
      Tendsto (fun k ↦ ∑ i : Fin (N k),
        if τ k i.succ ≤ t then (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 else 0)
        l (𝓝 (V t - V a))) :
    HasPathwiseQuadVarAlong X V a b l τ :=
  ⟨hX_cont, hV_cont, ⟨hτ_mono, hτ_zero, hτ_last⟩, ⟨δ, hmesh, hδ⟩, fun _ hh ↦
    tendsto_sum_stieltjes_of_prefix hab hτ_mono hτ_zero hτ_last
      (fun _ _ ↦ sq_nonneg _) (fun _ _ heq ↦ by simp [heq])
      (exists_max_sq_oscillation hX_cont hτ_mono hτ_zero hτ_last hmesh hδ) hprefix hh⟩

private lemma tendsto_leftRiemannSum_of_continuousOn {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) {κ : Type*} {l : Filter κ} {N : κ → ℕ}
    {τ : ∀ k, Fin (N k + 1) → ℝ} (hτ_mono : ∀ k, Monotone (τ k))
    (hτ_zero : ∀ k, τ k 0 = a) (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i : Fin (N k), g (τ k i.castSucc) * (τ k i.succ - τ k i.castSucc))
      l (𝓝 (∫ s in a..b, g s)) := by
  rw [intervalIntegral.integral_of_le hab, Real.volume_eq_stieltjes_id]
  have hδ0 : Tendsto (fun k ↦ max (δ k) 0) l (𝓝 0) := by
    simpa only [max_self] using hδ.max (tendsto_const_nhds (x := (0 : ℝ)))
  refine tendsto_sum_stieltjes_of_prefix hab hτ_mono hτ_zero hτ_last
    (fun k i ↦ sub_nonneg.mpr (hτ_mono k (Fin.castSucc_le_succ i))) (fun _ _ h ↦ by simp [h])
    ⟨fun k ↦ max (δ k) 0, fun _ ↦ le_max_right _ _, fun k i ↦ (hmesh k i).trans (le_max_left _ _),
      hδ0⟩ (fun t ht ↦ ?_) hg
  have herr : Tendsto (fun k ↦ ∑ i : Fin (N k),
      if τ k i.castSucc ≤ t ∧ t < τ k i.succ then t - τ k i.castSucc else 0) l (𝓝 0) :=
    squeeze_zero
      (fun k ↦ sum_nonneg fun i _ ↦ by split_ifs with h; exacts [sub_nonneg.mpr h.1, le_rfl])
      (fun k ↦ (sum_le_sum fun i _ ↦ by
          split_ifs with h
          · exact sub_le_sub_right h.2.le _
          · exact le_rfl).trans
        (sum_straddle_le (hτ_mono k) (le_max_right (δ k) 0)
          (fun i ↦ ⟨sub_nonneg.mpr (hτ_mono k (Fin.castSucc_le_succ i)),
            (hmesh k i).trans (le_max_left _ _)⟩) t)) hδ0
  have hlim : Tendsto (fun k ↦ (t - a) - ∑ i : Fin (N k),
      if τ k i.castSucc ≤ t ∧ t < τ k i.succ then t - τ k i.castSucc else 0)
      l (𝓝 (StieltjesFunction.id t - StieltjesFunction.id a)) := by
    simpa only [StieltjesFunction.id_apply, id_eq, sub_zero] using
      (tendsto_const_nhds (x := t - a)).sub herr
  refine hlim.congr fun k ↦ ?_
  have hsum_t := Fin.sum_univ_succ_sub_castSucc (fun j ↦ min (τ k j) t)
  rw [hτ_last k, hτ_zero k, min_eq_right ht.2, min_eq_left ht.1] at hsum_t
  rw [← hsum_t, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have := hτ_mono k (Fin.castSucc_le_succ i)
  split_ifs <;> grind

private lemma contDiff_deriv_snd {F : ℝ → ℝ → ℝ} {n : ℕ}
    (hF : ContDiff ℝ (n + 1) (Function.uncurry F)) :
    ContDiff ℝ n (Function.uncurry fun t x ↦ deriv (F t) x) := by
  have heq : (Function.uncurry fun t x ↦ deriv (F t) x) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry F) p (0, 1) := by
    ext ⟨t, x⟩
    exact (HasFDerivAt.comp_hasDerivAt x
      ((hF.differentiable (by simp)).differentiableAt (x := (t, x))).hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_const x t) (hasDerivAt_id x))).deriv
  rw [heq]; exact (hF.fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const

private lemma contDiff_deriv_fst {F : ℝ → ℝ → ℝ} {n : ℕ}
    (hF : ContDiff ℝ (n + 1) (Function.uncurry F)) :
    ContDiff ℝ n (Function.uncurry fun t x ↦ deriv (fun u ↦ F u x) t) := by
  have hswap : ContDiff ℝ (n + 1) (Function.uncurry fun x t ↦ F t x) :=
    hF.comp (contDiff_snd.prodMk contDiff_fst)
  have hc := (contDiff_deriv_snd hswap).comp (contDiff_snd.prodMk contDiff_fst)
  have heq : ((Function.uncurry fun x t ↦ deriv (fun u ↦ F u x) t) ∘ fun p : ℝ × ℝ ↦ (p.2, p.1)) =
      Function.uncurry fun t x ↦ deriv (fun u ↦ F u x) t := by ext ⟨_, _⟩; rfl
  rwa [heq] at hc

/-- **Space-time `C²(ℝ × ℝ)` Föllmer–Itô formula**: if `HasPathwiseQuadVarAlong X V a b l τ`
(`a ≤ b`) and `Function.uncurry F` is `C²`, then the spatial Riemann–Itô sums
`∑ i, ∂_x F(τ_i, X(τ_i)) (X(τ_{i+1}) - X(τ_i))` converge along `l` to
`F b (X b) - F a (X a) - ∫ s in a..b, ∂_t F(s, X s)`
`- (1/2) ∫ s in Ioc a b, ∂_{xx} F(s, X s) ∂V.measure`. -/
theorem HasPathwiseQuadVarAlong.tendsto_spacetime_ito
    {X : ℝ → ℝ} {V : StieltjesFunction ℝ} {a b : ℝ} {κ : Type*} {l : Filter κ}
    {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hX : HasPathwiseQuadVarAlong X V a b l τ) (hab : a ≤ b)
    {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ 2 (Function.uncurry F)) :
    Tendsto (fun k ↦ ∑ i : Fin (N k),
        deriv (F (τ k i.castSucc)) (X (τ k i.castSucc)) *
          (X (τ k i.succ) - X (τ k i.castSucc))) l
      (𝓝 (F b (X b) - F a (X a) - (∫ s in a..b, deriv (fun t ↦ F t (X s)) s) -
        (1 / 2) * ∫ s in Ioc a b, deriv (deriv (F s)) (X s) ∂V.measure)) := by
  have htot := hX.tendsto_covariationSum_self hab
  obtain ⟨hX_cont, _, ⟨hτ_mono, hτ_zero, hτ_last⟩, ⟨δ, hmesh, hδ⟩, hqv⟩ := hX
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hX_cont
  let c : ℝ := -|M|
  let d : ℝ := |M|
  have hcd : ∀ t ∈ Icc a b, X t ∈ Icc c d := fun t ht ↦
    abs_le.mp ((by simpa [Real.norm_eq_abs] using hM t ht : |X t| ≤ M).trans (le_abs_self M))
  have hF2 : ContDiff ℝ ((1 : ℕ) + 1) (Function.uncurry F) := hF
  have hFt_cont : ContinuousOn (fun s ↦ deriv (fun t ↦ F t (X s)) s) (Icc a b) :=
    (contDiff_deriv_fst hF2).continuous.comp_continuousOn (continuousOn_id.prodMk hX_cont)
  have hFxx_cont : ContinuousOn (fun s ↦ deriv (deriv (F s)) (X s)) (Icc a b) :=
    (contDiff_deriv_snd (contDiff_deriv_snd hF2 :
      ContDiff ℝ ((0 : ℕ) + 1) _)).continuous.comp_continuousOn (continuousOn_id.prodMk hX_cont)
  have hmem (k : κ) (j : Fin (N k + 1)) : τ k j ∈ Icc a b :=
    ⟨hτ_zero k ▸ hτ_mono k (Fin.zero_le j), hτ_last k ▸ hτ_mono k (Fin.le_last j)⟩
  have ht_riem := tendsto_leftRiemannSum_of_continuousOn hab hFt_cont
    hτ_mono hτ_zero hτ_last hmesh hδ
  have hxx_qv := hqv (fun s ↦ deriv (deriv (F s)) (X s)) hFxx_cont
  let R (k : κ) : ℝ := ∑ i : Fin (N k),
    (F (τ k i.succ) (X (τ k i.succ)) - F (τ k i.castSucc) (X (τ k i.castSucc)) -
      deriv (fun u ↦ F u (X (τ k i.castSucc))) (τ k i.castSucc) * (τ k i.succ - τ k i.castSucc) -
      deriv (F (τ k i.castSucc)) (X (τ k i.castSucc)) * (X (τ k i.succ) - X (τ k i.castSucc)) -
      (1 / 2) * deriv (deriv (F (τ k i.castSucc))) (X (τ k i.castSucc)) *
        (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2)
  have hR_zero : Tendsto R l (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let L : ℝ := (b - a) + (V b - V a) + 1
    have hL_pos : 0 < L := by linarith [V.mono hab]
    obtain ⟨η_F, hη_F, hrem⟩ := exists_pos_spacetime_taylor_bound_on_Icc hF
      (a := a) (b := b) (c := c) (d := d) (ε := ε / (2 * L)) (div_pos hε (by positivity))
    obtain ⟨η_X, hη_X, hosc_X⟩ := Metric.uniformContinuousOn_iff_le.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hX_cont) η_F hη_F
    filter_upwards [hδ.eventually (Iio_mem_nhds (lt_min hη_F hη_X)),
      htot.eventually (Iio_mem_nhds (lt_add_one (V b - V a)))] with k hk htot_k
    have hk_F : δ k ≤ η_F := (le_of_lt hk).trans (min_le_left _ _)
    have hk_X : δ k ≤ η_X := (le_of_lt hk).trans (min_le_right _ _)
    rw [Real.dist_eq, sub_zero]
    calc
      |R k| ≤ ∑ i : Fin (N k), (ε / (2 * L)) *
            ((τ k i.succ - τ k i.castSucc) + (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
          have hdt_nn : 0 ≤ τ k i.succ - τ k i.castSucc :=
            sub_nonneg.mpr (hτ_mono k (Fin.castSucc_le_succ i))
          have hdt_F : |τ k i.succ - τ k i.castSucc| ≤ η_F := by
            rw [abs_of_nonneg hdt_nn]; exact (hmesh k i).trans hk_F
          have hdist_X : dist (τ k i.succ) (τ k i.castSucc) ≤ η_X := by
            rw [Real.dist_eq, abs_of_nonneg hdt_nn]; exact (hmesh k i).trans hk_X
          simpa only [abs_of_nonneg hdt_nn] using
            hrem _ (hmem k i.castSucc) _ (hmem k i.succ)
              _ (hcd _ (hmem k i.castSucc)) _ (hcd _ (hmem k i.succ)) hdt_F
              (by simpa [Real.dist_eq] using hosc_X _ (hmem k i.succ) _ (hmem k i.castSucc) hdist_X)
      _ = (ε / (2 * L)) * ((b - a) + covariationSum X X (τ k)) := by
          rw [← mul_sum, sum_add_distrib, Fin.sum_univ_succ_sub_castSucc,
            hτ_last k, hτ_zero k, covariationSum_self]
      _ ≤ (ε / (2 * L)) * L :=
          mul_le_mul_of_nonneg_left (by dsimp [L]; linarith) (div_nonneg hε.le (by positivity))
      _ < ε := by rw [show ε / (2 * L) * L = ε / 2 by field_simp]; exact half_lt_self hε
  have htel (k : κ) : (∑ i : Fin (N k),
        deriv (F (τ k i.castSucc)) (X (τ k i.castSucc)) * (X (τ k i.succ) - X (τ k i.castSucc))) =
      F b (X b) - F a (X a) -
        (∑ i : Fin (N k), deriv (fun u ↦ F u (X (τ k i.castSucc))) (τ k i.castSucc) *
          (τ k i.succ - τ k i.castSucc)) -
        (1 / 2) * (∑ i : Fin (N k), deriv (deriv (F (τ k i.castSucc))) (X (τ k i.castSucc)) *
          (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2) - R k := by
    have hsum_F : ∑ i : Fin (N k),
        (F (τ k i.succ) (X (τ k i.succ)) - F (τ k i.castSucc) (X (τ k i.castSucc))) =
        F b (X b) - F a (X a) := by
      simpa only [hτ_last k, hτ_zero k] using
        Fin.sum_univ_succ_sub_castSucc (fun j : Fin (N k + 1) ↦ F (τ k j) (X (τ k j)))
    rw [← hsum_F]; dsimp only [R]
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  simp_rw [htel]
  simpa only [sub_zero] using
    ((tendsto_const_nhds.sub ht_riem).sub (hxx_qv.const_mul (1 / 2))).sub hR_zero

/-- **Föllmer's spatial `C²` pathwise Itô formula**: if `HasPathwiseQuadVarAlong X V a b l τ`
(`a ≤ b`) and `f : ℝ → ℝ` is `C²`, then `leftItoSum (deriv f ∘ X) X (τ k)` converges along `l` to
`f (X b) - f (X a) - (1 / 2) * ∫ s in Ioc a b, deriv (deriv f) (X s) ∂V.measure`. -/
theorem HasPathwiseQuadVarAlong.tendsto_leftItoSum_comp
    {X : ℝ → ℝ} {V : StieltjesFunction ℝ} {a b : ℝ} {κ : Type*} {l : Filter κ}
    {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hX : HasPathwiseQuadVarAlong X V a b l τ) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Tendsto (fun k ↦ leftItoSum (deriv f ∘ X) X (τ k)) l
      (𝓝 (f (X b) - f (X a) -
        (1 / 2) * ∫ s in Ioc a b, deriv (deriv f) (X s) ∂V.measure)) := by
  have hF_c2 : ContDiff ℝ 2 (Function.uncurry fun (_ : ℝ) y ↦ f y) := hf.comp contDiff_snd
  simpa [leftItoSum_def, Function.comp_apply] using hX.tendsto_spacetime_ito hab hF_c2

/-- Linear-clock specialization (`V = StieltjesFunction.id`) of Föllmer's pathwise Itô formula:
the quadratic-variation integral becomes the Lebesgue interval integral `∫ s in a..b, f''(X s)`. -/
theorem HasPathwiseQuadVarAlong.tendsto_leftItoSum_comp_id
    {X : ℝ → ℝ} {a b : ℝ} {κ : Type*} {l : Filter κ}
    {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hX : HasPathwiseQuadVarAlong X StieltjesFunction.id a b l τ) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Tendsto (fun k ↦ leftItoSum (deriv f ∘ X) X (τ k)) l
      (𝓝 (f (X b) - f (X a) - (1 / 2) * ∫ s in a..b, deriv (deriv f) (X s))) := by
  have h := hX.tendsto_leftItoSum_comp hab hf
  rwa [← Real.volume_eq_stieltjes_id, ← intervalIntegral.integral_of_le hab] at h

/-! ### Continuous bounded-variation vanishing and perturbation invariance -/

/-- A continuous function of bounded variation on `[a, b]` has vanishing quadratic variation along
every vanishing-mesh monotone partition family of `[a, b]`. -/
theorem tendsto_covariationSum_self_of_boundedVariationOn
    {A : ℝ → ℝ} {a b : ℝ}
    (hA_cont : ContinuousOn A (Icc a b)) (hA_bv : BoundedVariationOn A (Icc a b))
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = a)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ covariationSum A A (τ k)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let V : ℝ := (eVariationOn A (Icc a b)).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hA_cont) (ε / (V + 1))
    (div_pos hε (by positivity))
  filter_upwards [hδ.eventually (Iio_mem_nhds hη)] with k hk
  have hmem (j : Fin (N k + 1)) : τ k j ∈ Icc a b :=
    ⟨hτ_zero k ▸ hτ_mono k (Fin.zero_le j), hτ_last k ▸ hτ_mono k (Fin.le_last j)⟩
  have hstep_osc (i : Fin (N k)) :
      |A (τ k i.succ) - A (τ k i.castSucc)| ≤ ε / (V + 1) := by
    have hdist : dist (τ k i.succ) (τ k i.castSucc) ≤ η := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hτ_mono k (Fin.castSucc_le_succ i)))]
      exact (hmesh k i).trans (le_of_lt hk)
    simpa [Real.dist_eq] using hosc _ (hmem i.succ) _ (hmem i.castSucc) hdist
  have hsum_abs : ∑ i : Fin (N k), |A (τ k i.succ) - A (τ k i.castSucc)| ≤ V := by
    let u (m : ℕ) : ℝ := τ k (Fin.ofNat (N k + 1) (min m (N k)))
    have hu_eq (j : Fin (N k + 1)) : u j = τ k j := by
      simp [u, min_eq_left (Nat.le_of_lt_succ j.isLt)]
    have hu_mono : Monotone u := fun m₁ m₂ hm ↦
      hτ_mono k (by simp [Fin.ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (min_le_right _ _)),
        min_le_min_right (N k) hm])
    have hreal := ENNReal.toReal_mono hA_bv
      (eVariationOn.sum_le (f := A) (s := Icc a b) (n := N k) hu_mono fun m ↦ hmem _)
    rw [ENNReal.toReal_sum (fun _ _ ↦ edist_ne_top _ _), ← Fin.sum_univ_eq_sum_range] at hreal
    refine (sum_le_sum fun i _ ↦ ?_).trans hreal
    rw [show u (i + 1) = τ k i.succ from hu_eq i.succ,
      show u i = τ k i.castSucc from hu_eq i.castSucc,
      edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (covariationSum_self_nonneg A (τ k)),
    covariationSum_self]
  calc
    ∑ i : Fin (N k), (A (τ k i.succ) - A (τ k i.castSucc)) ^ 2
      = ∑ i : Fin (N k), |A (τ k i.succ) - A (τ k i.castSucc)| *
          |A (τ k i.succ) - A (τ k i.castSucc)| := sum_congr rfl fun _ _ ↦ by rw [← sq_abs, sq]
    _ ≤ (ε / (V + 1)) * V := by
        refine (sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (hstep_osc i) (abs_nonneg _)).trans ?_
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hsum_abs (div_nonneg hε.le (by positivity))
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith

/-- Cross-covariation `covariationSum Y A (τ k)` vanishes along `l` whenever `A` is continuous of
bounded variation on `[a, b]` and `covariationSum Y Y (τ k)` is eventually bounded along `l`. -/
theorem tendsto_covariationSum_of_boundedVariationOn_right
    {Y A : ℝ → ℝ} {a b : ℝ}
    (hA_cont : ContinuousOn A (Icc a b)) (hA_bv : BoundedVariationOn A (Icc a b))
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = a)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0))
    (hY_bdd : ∃ M : ℝ, ∀ᶠ k in l, covariationSum Y Y (τ k) ≤ M) :
    Tendsto (fun k ↦ covariationSum Y A (τ k)) l (𝓝 0) := by
  obtain ⟨M, hM⟩ := hY_bdd
  have hAA := tendsto_covariationSum_self_of_boundedVariationOn hA_cont hA_bv
    hτ_mono hτ_zero hτ_last hmesh hδ
  have hsq : Tendsto (fun k ↦ covariationSum Y A (τ k) ^ 2) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hAA.const_mul (max M 0)) (.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [hM] with k hk
    exact (sq_covariationSum_le Y A (τ k)).trans
      (mul_le_mul_of_nonneg_right (hk.trans (le_max_left _ _))
        (covariationSum_self_nonneg A (τ k)))
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (by simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsq.sqrt)

/-- Perturbation invariance of Föllmer's pathwise quadratic variation under adding a continuous
bounded-variation trajectory `A` on `[a, b]`. -/
theorem HasPathwiseQuadVarAlong.add_of_boundedVariationOn
    {X A : ℝ → ℝ} {V : StieltjesFunction ℝ} {a b : ℝ} {κ : Type*} {l : Filter κ}
    {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hX : HasPathwiseQuadVarAlong X V a b l τ) (hab : a ≤ b)
    (hA_cont : ContinuousOn A (Icc a b)) (hA_bv : BoundedVariationOn A (Icc a b)) :
    HasPathwiseQuadVarAlong (X + A) V a b l τ := by
  have htot := hX.tendsto_covariationSum_self hab
  obtain ⟨hX_cont, hV_cont, ⟨hτ_mono, hτ_zero, hτ_last⟩, ⟨δ, hmesh, hδ⟩, hqv⟩ := hX
  refine ⟨hX_cont.add hA_cont, hV_cont, ⟨hτ_mono, hτ_zero, hτ_last⟩, ⟨δ, hmesh, hδ⟩, fun h hh ↦ ?_⟩
  have hmem (k : κ) (j : Fin (N k + 1)) : τ k j ∈ Icc a b :=
    ⟨hτ_zero k ▸ hτ_mono k (Fin.zero_le j), hτ_last k ▸ hτ_mono k (Fin.le_last j)⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  have hAA := tendsto_covariationSum_self_of_boundedVariationOn hA_cont hA_bv
    hτ_mono hτ_zero hτ_last hmesh hδ
  have hcross_abs : Tendsto (fun k ↦ ∑ i : Fin (N k),
      |X (τ k i.succ) - X (τ k i.castSucc)| * |A (τ k i.succ) - A (τ k i.castSucc)|) l (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ (∑ i : Fin (N k),
        |X (τ k i.succ) - X (τ k i.castSucc)| * |A (τ k i.succ) - A (τ k i.castSucc)|) ^ 2)
        l (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hAA.const_mul (V b - V a + 1)) (.of_forall fun _ ↦ sq_nonneg _) ?_
      filter_upwards [htot.eventually (Iio_mem_nhds (lt_add_one (V b - V a)))] with k hk
      exact (sq_sum_abs_mul_le_covariationSum X A (τ k)).trans
        (mul_le_mul_of_nonneg_right (le_of_lt hk) (covariationSum_self_nonneg A (τ k)))
    have hsqrt : Tendsto (fun k ↦ √((∑ i : Fin (N k),
        |X (τ k i.succ) - X (τ k i.castSucc)| * |A (τ k i.succ) - A (τ k i.castSucc)|) ^ 2))
        l (𝓝 0) := by simpa only [Real.sqrt_zero] using hsq.sqrt
    exact hsqrt.congr fun k ↦
      Real.sqrt_sq (sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have herr : Tendsto (fun k ↦ ∑ i : Fin (N k), h (τ k i.castSucc) *
      ((2 * (X (τ k i.succ) - X (τ k i.castSucc)) * (A (τ k i.succ) - A (τ k i.castSucc))) +
        (A (τ k i.succ) - A (τ k i.castSucc)) ^ 2)) l (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (by simpa using ((hcross_abs.const_mul 2).add hAA).const_mul (max C 0))
    rw [Real.norm_eq_abs]
    calc
      |∑ i : Fin (N k), h (τ k i.castSucc) *
          ((2 * (X (τ k i.succ) - X (τ k i.castSucc)) * (A (τ k i.succ) - A (τ k i.castSucc))) +
            (A (τ k i.succ) - A (τ k i.castSucc)) ^ 2)|
        ≤ ∑ i : Fin (N k), max C 0 *
            (2 * (|X (τ k i.succ) - X (τ k i.castSucc)| * |A (τ k i.succ) - A (τ k i.castSucc)|) +
              (A (τ k i.succ) - A (τ k i.castSucc)) ^ 2) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
          rw [abs_mul]
          have hC0 : |h (τ k i.castSucc)| ≤ C := by
            simpa [Real.norm_eq_abs] using hC _ (hmem k i.castSucc)
          refine mul_le_mul (hC0.trans (le_max_left _ _)) ((abs_add_le _ _).trans ?_)
            (abs_nonneg _) (le_max_right _ _)
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg (sq_nonneg (A (τ k i.succ) - A (τ k i.castSucc))), mul_assoc]
      _ = max C 0 * (2 * (∑ i : Fin (N k),
            |X (τ k i.succ) - X (τ k i.castSucc)| * |A (τ k i.succ) - A (τ k i.castSucc)|) +
          covariationSum A A (τ k)) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum, covariationSum_self]
  have hsplit (k : κ) : (∑ i : Fin (N k), h (τ k i.castSucc) *
        ((X + A) (τ k i.succ) - (X + A) (τ k i.castSucc)) ^ 2) =
      (∑ i : Fin (N k), h (τ k i.castSucc) * (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2) +
      (∑ i : Fin (N k), h (τ k i.castSucc) *
        ((2 * (X (τ k i.succ) - X (τ k i.castSucc)) * (A (τ k i.succ) - A (τ k i.castSucc))) +
          (A (τ k i.succ) - A (τ k i.castSucc)) ^ 2)) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring
  simp_rw [hsplit]; simpa only [add_zero] using (hqv h hh).add herr

end PathwiseCalculus

end ProbabilityTheory

end
