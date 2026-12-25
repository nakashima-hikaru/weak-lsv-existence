module

public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import TauCeti.MeasureTheory.Measure.NNReal

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Stopping-Time Consistency and Pathwise Locality of the Brownian Itô Integral

This module establishes stopping-time consistency, pathwise locality, and driver congruence for
the `L²` Brownian Itô integral `TauCeti.Probability.IsFilteredPreBrownianReal.itoIntegral` on raw
filtrations without right-continuity or null-completion hypotheses:
1. Dyadic right-continuous stopping approximation (`dyadicCeilTime`) proving that cutting a
   `BrownianIntegrable` integrand off after any `ℱ`-stopping time `τ` yields an Itô integral
   `P`-indistinguishable from `stoppedProcess (hW.itoIntegral H) τ`
   (`itoIntegral_ite_le_indist`, `stoppedProcess_itoIntegral_indist`).
2. Pathwise locality via vanishing quadratic-energy threshold stopping times
   (`itoIntegral_eq_zero_on_ae_event`, `itoIntegral_eq_zero_on_event_ae`).
3. Congruence under replacing the driving filtered Brownian motion by a `P`-indistinguishable
   filtered Brownian motion (`itoIntegral_congr_driver_indist`).

## Main declarations

* `TauCeti.Probability.IsFilteredPreBrownianReal`: `itoIntegral_ite_le_indist`,
  `stoppedProcess_itoIntegral_indist`, `itoIntegral_eq_zero_on_ae_event`,
  `itoIntegral_eq_zero_on_event_ae`, `itoIntegral_congr_driver_indist`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}

private lemma itoIntegral_indicator_Ioi_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H)
    {s : ℝ≥0} {B : Set Ω} (hB : MeasurableSet[ℱ s] B) :
    hW.itoIntegral (fun t ω ↦ (Ioi s ×ˢ B).indicator (Function.uncurry H) (t, ω)) ≡ᵐ[P]
      fun t ω ↦ B.indicator (fun ω' ↦
        hW.itoIntegral H t ω' - hW.itoIntegral H (min t s) ω') ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let HB : ℝ≥0 → Ω → ℝ := fun t ω ↦ (Ioi s ×ˢ B).indicator (Function.uncurry H) (t, ω)
  have hHB : BrownianIntegrable ℱ P HB :=
    ⟨hH.isStronglyPredictable.indicator (measurableSet_predictable_Ioi_prod hB), fun T ↦
      (hH.memLp T).indicator (measurableSet_Ioi.prod (ℱ.le s B hB)).nullMeasurableSet⟩
  have hcr : ∀ᵐ ω ∂P, Continuous (fun t ↦ B.indicator (fun ω' ↦
      hW.itoIntegral H t ω' - hW.itoIntegral H (min t s) ω') ω) :=
    (hW.ae_continuous_itoIntegral hc hH).mono fun ω hω ↦ by
      by_cases hωB : ω ∈ B <;> [ (simp only [indicator_of_mem hωB]; fun_prop);
        (simp only [indicator_of_notMem hωB]; exact continuous_const) ]
  rw [indist_iff_forall_ae_eq (hW.ae_continuous_itoIntegral hc hHB) hcr]; intro t
  obtain ⟨n₀, τ₀, a₀, C, -, hτ₀, ha₀, hb₀, herr₀⟩ := hH.exists_seq_simpleHolding_tendsto_eLpNorm
  have ha₀₂ (m j : ℕ) (hj : j < n₀ m) : MemLp (a₀ m j) 2 P :=
    MemLp.of_bound ((ha₀ m j hj).mono (ℱ.le _)).aestronglyMeasurable (C m)
      (.of_forall (hb₀ m j hj))
  let τ₁ (m j : ℕ) : ℝ≥0 := max (τ₀ m j) s
  let a₁ (m j : ℕ) (ω : Ω) : ℝ := B.indicator (a₀ m j) ω
  have hτ₁ (m : ℕ) : MonotoneOn (τ₁ m) (Iic (n₀ m)) :=
    fun _ hi _ hj hij ↦ max_le_max_right s ((hτ₀ m).monotoneOn hi hj hij)
  have ha₁ (m j : ℕ) (hj : j < n₀ m) : StronglyMeasurable[ℱ (τ₁ m j)] (a₁ m j) :=
    ((ha₀ m j hj).mono (ℱ.mono (le_max_left _ _))).indicator (ℱ.mono (le_max_right _ _) _ hB)
  have ha₁₂ (m j : ℕ) (hj : j < n₀ m) : MemLp (a₁ m j) 2 P :=
    (ha₀₂ m j hj).indicator (ℱ.le s B hB).nullMeasurableSet
  have hhold₁ (m : ℕ) (u : ℝ≥0) (ω : Ω) : simpleHolding (τ₁ m) (n₀ m) (a₁ m) u ω =
      (Ioi s ×ˢ B).indicator (Function.uncurry (simpleHolding (τ₀ m) (n₀ m) (a₀ m))) (u, ω) := by
    simp only [simpleHolding_def, τ₁, a₁]; by_cases hp : (u, ω) ∈ Ioi s ×ˢ B
    · rw [indicator_of_mem hp]; dsimp only [Function.uncurry]; rw [simpleHolding_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hm : u ∈ Ioc (max (τ₀ m j) s) (max (τ₀ m (j + 1)) s) ↔
          u ∈ Ioc (τ₀ m j) (τ₀ m (j + 1)) := by
        simp only [mem_Ioc, max_lt_iff, le_max_iff]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2.resolve_right hp.1.not_ge⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hp.1⟩, Or.inl h2⟩⟩
      by_cases hj : u ∈ Ioc (τ₀ m j) (τ₀ m (j + 1)) <;>
        [rw [indicator_of_mem (hm.mpr hj), indicator_of_mem hj, indicator_of_mem hp.2];
         rw [indicator_of_notMem (mt hm.mp hj), indicator_of_notMem hj]]
    · rw [indicator_of_notMem hp]; simp only [mem_prod, mem_Ioi, not_and_or] at hp
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases hp with hus | hωB
      · exact indicator_of_notMem
          (fun h : u ∈ Ioc _ _ ↦ hus (lt_of_le_of_lt (le_max_right _ _) h.1)) _
      · by_cases hj : u ∈ Ioc (max (τ₀ m j) s) (max (τ₀ m (j + 1)) s) <;> simp [hj, hωB]
  have hgains₁ (m : ℕ) (ω : Ω) : simpleGains (τ₁ m) (n₀ m) (a₁ m) W t ω =
      B.indicator (fun ω' ↦ simpleGains (τ₀ m) (n₀ m) (a₀ m) W t ω' -
        simpleGains (τ₀ m) (n₀ m) (a₀ m) W (min t s) ω') ω := by
    by_cases hωB : ω ∈ B
    · simp only [indicator_of_mem hωB, simpleGains_def, a₁, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hstep := (hτ₀ m).monotoneOn (Finset.mem_range.mp hj).le
        (Finset.mem_range.mp hj) (Nat.le_succ j)
      dsimp [τ₁]; rcases le_total t s with hts | hst
      · rw [min_eq_left hts, min_eq_right (hts.trans (le_max_right _ _)),
          min_eq_right (hts.trans (le_max_right _ _))]; ring
      · rw [min_eq_right hst]; rcases le_total (τ₀ m (j + 1)) s with h1 | h1
        · rw [max_eq_right h1, max_eq_right (hstep.trans h1), min_eq_left h1,
            min_eq_left (hstep.trans h1), min_eq_left (h1.trans hst),
            min_eq_left ((hstep.trans h1).trans hst)]; ring
        · rcases le_total (τ₀ m j) s with h2 | h2
          · rw [max_eq_left h1, max_eq_right h2, min_eq_right h1, min_eq_left h2, min_eq_left hst,
              min_eq_left (h2.trans hst)]; ring
          · rw [max_eq_left h1, max_eq_left h2, min_eq_right h1, min_eq_right h2]; ring
    · simp [simpleGains_def, a₁, indicator_of_notMem hωB]
  have herr₁ : Tendsto (fun m ↦ eLpNorm
      (fun p ↦ simpleHolding (τ₁ m) (n₀ m) (a₁ m) p.1 p.2 - HB p.1 p.2) 2
        ((timeMeasure t).prod P)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herr₀ t)
      (fun _ ↦ zero_le) fun m ↦ eLpNorm_mono_ae
        (by simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def, Pi.sub_def,
              Function.uncurry_def] using (((brownianIntegrable_simpleHolding (ha₁ m)
                (ha₁₂ m)).memLp t).sub (hHB.memLp t)).aestronglyMeasurable)
        (.of_forall fun p ↦ by
          rw [hhold₁ m p.1 p.2]; dsimp [HB]
          by_cases hp : p ∈ Ioi s ×ˢ B <;> simp [hp, Function.uncurry])
  have hm_rhs : MemLp (fun ω ↦ B.indicator (fun ω' ↦
      hW.itoIntegral H t ω' - hW.itoIntegral H (min t s) ω') ω) 2 P :=
    ((hW.memLp_itoIntegral hc hH t).sub (hW.memLp_itoIntegral hc hH (min t s))).indicator
      (ℱ.le s B hB).nullMeasurableSet
  have ht₂ : Tendsto (fun m ↦ eLpNorm
      (simpleGains (τ₁ m) (n₀ m) (a₁ m) W t - fun ω ↦ B.indicator (fun ω' ↦
        hW.itoIntegral H t ω' - hW.itoIntegral H (min t s) ω') ω) 2 P) atTop (𝓝 0) := by
    have hA := (hW.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains t
      n₀ τ₀ a₀ (fun m ↦ (hτ₀ m).monotoneOn) ha₀ ha₀₂ (herr₀ t)
    have hB_lim := (hW.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains (min t s)
      n₀ τ₀ a₀ (fun m ↦ (hτ₀ m).monotoneOn) ha₀ ha₀₂ (herr₀ (min t s))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hA.add hB_lim) (fun _ ↦ zero_le) fun m ↦ ?_
    refine (eLpNorm_mono_ae
      ((hW.memLp_simpleGains (hτ₁ m) (ha₁ m) (ha₁₂ m) t).sub hm_rhs).aestronglyMeasurable
      (g := (simpleGains (τ₀ m) (n₀ m) (a₀ m) W t - hW.itoIntegral H t) -
        (simpleGains (τ₀ m) (n₀ m) (a₀ m) W (min t s) - hW.itoIntegral H (min t s)))
      (.of_forall fun ω ↦ ?_)).trans (eLpNorm_sub_le one_le_two)
    simp only [Pi.sub_apply, hgains₁ m ω]; by_cases hωB : ω ∈ B
    · simp only [indicator_of_mem hωB]; exact le_of_eq (by congr 1; ring)
    · simp [indicator_of_notMem hωB]
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hW.memLp_simpleGains (hτ₁ m) (ha₁ m) (ha₁₂ m) t)
    (hW.memLp_itoIntegral hc hHB t) hm_rhs
    ((hW.isBrownianItoIntegral_itoIntegral hc hHB).tendsto_simpleGains t
      n₀ τ₁ a₁ hτ₁ ha₁ ha₁₂ herr₁) ht₂

private lemma itoIntegral_indicator_Ioc_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H)
    (s r : ℝ≥0) {B : Set Ω} (hB : MeasurableSet[ℱ s] B) :
    hW.itoIntegral (fun t ω ↦ (Ioc s r ×ˢ B).indicator (Function.uncurry H) (t, ω)) ≡ᵐ[P]
      fun t ω ↦ B.indicator (fun ω' ↦
        hW.itoIntegral H (min t r) ω' - hW.itoIntegral H (min t (min s r)) ω') ω := by
  classical
  rw [show (fun t ω ↦ (Ioc s r ×ˢ B).indicator (Function.uncurry H) (t, ω)) =
      fun t ω ↦ (Ioi s ×ˢ B).indicator
        (Function.uncurry fun u ω' ↦ if u ≤ r then H u ω' else 0) (t, ω) by
    ext t ω; by_cases hs : s < t <;> by_cases hr : t ≤ r <;> by_cases hb : ω ∈ B <;>
      simp [mem_prod, mem_Ioc, mem_Ioi, hs, hr, hb, Function.uncurry]]
  exact (itoIntegral_indicator_Ioi_indist hW hc (hH.ite_le_const r) hB).trans
    ((hW.itoIntegral_indicator_Iic_indist hc hH r).mono fun ω hω t ↦ by
      by_cases hωB : ω ∈ B <;> simp [hωB, hω t, hω (min t s), min_assoc])

private lemma itoIntegral_dyadicCeilTime_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (d : ℕ) (t : ℝ≥0) :
    hW.itoIntegral (fun u ω ↦ if (u : WithTop ℝ≥0) ≤ dyadicCeilTime d (τ ω) then H u ω else 0) t
      =ᵐ[P] stoppedProcess (hW.itoIntegral H) (fun ω ↦ dyadicCeilTime d (τ ω)) t := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let σ (ω : Ω) : WithTop ℝ≥0 := dyadicCeilTime d (τ ω)
  have hσ : IsStoppingTime ℱ σ := hτ.dyadicCeilTime d
  let K : ℕ := ⌈t * 2 ^ d⌉₊; let g (k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2 ^ d
  have hgt : t ≤ g K := (le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _)
  have hg_mono : Monotone g :=
    fun _ _ hij ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)
  let B (k : ℕ) : Set Ω := {ω | (g k : WithTop ℝ≥0) < σ ω}
  have hB (k : ℕ) : MeasurableSet[ℱ (g k)] (B k) := hσ.measurableSet_gt (g k)
  let Hk (k : ℕ) : ℝ≥0 → Ω → ℝ :=
    fun u ω ↦ (Ioc (g k) (g (k + 1)) ×ˢ B k).indicator (Function.uncurry H) (u, ω)
  have hHk (k : ℕ) : BrownianIntegrable ℱ P (Hk k) :=
    ⟨hH.isStronglyPredictable.indicator (measurableSet_predictable_Ioc_prod _ _ (hB k)),
      fun T ↦ (hH.memLp T).indicator (measurableSet_Ioc.prod (ℱ.le _ _ (hB k))).nullMeasurableSet⟩
  have hsum_bi : ∀ N : ℕ, BrownianIntegrable ℱ P (fun u ω ↦ ∑ k ∈ Finset.range N, Hk k u ω) ∧
      hW.itoIntegral (fun u ω ↦ ∑ k ∈ Finset.range N, Hk k u ω) ≡ᵐ[P]
        fun u ω ↦ ∑ k ∈ Finset.range N, (B k).indicator
          (fun ω' ↦ hW.itoIntegral H (min u (g (k + 1))) ω' -
            hW.itoIntegral H (min u (g k)) ω') ω := fun N ↦ by
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact ⟨(brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩,
        hW.itoIntegral_zero_indist hc⟩
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      refine ⟨ih.1.add (hHk N), (hW.itoIntegral_add_indist hc ih.1 (hHk N)).trans ?_⟩
      filter_upwards [ih.2, itoIntegral_indicator_Ioc_indist hW hc hH (g N) (g (N + 1)) (hB N)]
        with ω h1 h2 u
      change hW.itoIntegral (fun u ω ↦ ∑ k ∈ Finset.range N, Hk k u ω) u ω +
        hW.itoIntegral (Hk N) u ω = _
      rw [h1 u, h2 u, min_eq_left (hg_mono (Nat.le_succ N))]
  have hσ_grid (ω : Ω) : σ ω = ⊤ ∨ ∃ m : ℕ, σ ω = (g m : WithTop ℝ≥0) := by
    dsimp [σ]; cases τ ω with
    | top => exact Or.inl (dyadicCeilTime_top d)
    | coe v => exact Or.inr ⟨⌈v * 2 ^ d⌉₊, dyadicCeilTime_coe d v⟩
  let H_trunc : ℝ≥0 → Ω → ℝ := fun u ω ↦
    if u ≤ g K then (if (u : WithTop ℝ≥0) ≤ σ ω then H u ω else 0) else 0
  have hcongr : hW.itoIntegral H_trunc ≡ᵐ[P]
      hW.itoIntegral (fun u ω ↦ ∑ k ∈ Finset.range K, Hk k u ω) := by
    refine hW.itoIntegral_congr_indist hc ((hH.ite_le hσ).ite_le_const (g K))
      (hsum_bi K).1.isStronglyPredictable fun T ↦ ?_
    have hnull : ((timeMeasure T).prod P) ({0} ×ˢ (univ : Set Ω)) = 0 := by
      rw [Measure.prod_prod, timeMeasure_singleton_zero, zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨u, ω⟩ hp
    have hu0 : 0 < u := pos_iff_ne_zero.mpr fun h0 ↦ hp ⟨h0, trivial⟩
    change H_trunc u ω = ∑ k ∈ Finset.range K, Hk k u ω; dsimp only [H_trunc, Hk]
    by_cases hugK : u ≤ g K
    · rw [ite_eq_left hugK]
      let k₀ : ℕ := ⌈u * 2 ^ d⌉₊ - 1
      have hc1 : 1 ≤ ⌈u * 2 ^ d⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
      have hle_ceil : ⌈u * 2 ^ d⌉₊ ≤ K := Nat.ceil_le.mpr ((le_div_iff₀ (by positivity)).mp hugK)
      have hk₀_lt : k₀ < K := by dsimp [k₀]; omega
      have hu_cell : u ∈ Ioc (g k₀) (g (k₀ + 1)) := by
        have hh := (Nat.ceil_eq_iff (by omega : ⌈u * 2 ^ d⌉₊ ≠ 0)).mp rfl
        dsimp [g, k₀]; rw [Nat.sub_add_cancel hc1]
        exact ⟨(div_lt_iff₀ (by positivity)).mpr hh.1, (le_div_iff₀ (by positivity)).mpr hh.2⟩
      rw [Finset.sum_eq_single k₀
        (fun k _ hne ↦ indicator_of_notMem (fun hc' : (u, ω) ∈ Ioc (g k) (g (k + 1)) ×ˢ B k ↦ by
          rcases lt_or_gt_of_ne hne with hlt | hgt_k
          · exact not_lt_of_ge (hc'.1.2.trans (hg_mono (Nat.succ_le_of_lt hlt))) hu_cell.1
          · exact not_lt_of_ge (hu_cell.2.trans (hg_mono (Nat.succ_le_of_lt hgt_k))) hc'.1.1) _)
        (fun hc' ↦ absurd (Finset.mem_range.mpr hk₀_lt) hc')]
      have hiff : (u : WithTop ℝ≥0) ≤ σ ω ↔ ω ∈ B k₀ := by
        dsimp [B]; rcases hσ_grid ω with htop | ⟨m, hm⟩
        · rw [htop]; exact ⟨fun _ ↦ WithTop.coe_lt_top _, fun _ ↦ le_top⟩
        · rw [hm]; change (u : WithTop ℝ≥0) ≤ (g m : WithTop ℝ≥0) ↔
            (g k₀ : WithTop ℝ≥0) < (g m : WithTop ℝ≥0)
          rw [WithTop.coe_le_coe, WithTop.coe_lt_coe]
          exact ⟨fun hle ↦ hu_cell.1.trans_le hle, fun hlt ↦ hu_cell.2.trans (hg_mono <| by
            by_contra hmk; exact hlt.not_ge (hg_mono (by omega)))⟩
      by_cases hB₀ : ω ∈ B k₀
      · rw [ite_eq_left (hiff.mpr hB₀),
          indicator_of_mem (⟨hu_cell, hB₀⟩ : (u, ω) ∈ Ioc (g k₀) (g (k₀ + 1)) ×ˢ B k₀)]; rfl
      · rw [ite_eq_right (mt hiff.mp hB₀),
          indicator_of_notMem fun hc' : (u, ω) ∈ Ioc (g k₀) (g (k₀ + 1)) ×ˢ B k₀ ↦ hB₀ hc'.2]
    · rw [ite_eq_right hugK]; symm
      exact Finset.sum_eq_zero fun k hk ↦ indicator_of_notMem (fun hc' : (u, ω) ∈ Ioc _ _ ×ˢ _ ↦
        hugK (hc'.1.2.trans (hg_mono (Finset.mem_range.mp hk)))) _
  filter_upwards [(hW.itoIntegral_indicator_Iic_indist hc (hH.ite_le hσ) (g K)).ae_eq_eval t,
    hcongr.ae_eq_eval t, (hsum_bi K).2.ae_eq_eval t,
    hW.itoIntegral_zero_ae_eq hc hH] with ω hstop_gK h1 h2 hI0
  have ht_min : min t (g K) = t := min_eq_left hgt
  rw [← ht_min, ← hstop_gK, ht_min, h1, h2]
  have htel : ∑ k ∈ Finset.range K, (B k).indicator
      (fun ω' ↦ hW.itoIntegral H (min t (g (k + 1))) ω' - hW.itoIntegral H (min t (g k)) ω') ω =
      stoppedProcess (hW.itoIntegral H) σ t ω - hW.itoIntegral H 0 ω := by
    rcases hσ_grid ω with htop | ⟨m, hm⟩
    · rw [Finset.sum_congr rfl fun k _ ↦
          indicator_of_mem (by dsimp [B]; rw [htop]; exact WithTop.coe_lt_top _) _,
        Finset.sum_range_sub (fun k ↦ hW.itoIntegral H (min t (g k)) ω),
        ht_min, show g 0 = 0 by simp [g], min_zero, stoppedProcess_eq_of_le (htop ▸ le_top)]
    · have hB_iff (k : ℕ) : ω ∈ B k ↔ k < m := by
        change (g k : WithTop ℝ≥0) < σ ω ↔ k < m
        rw [hm, WithTop.coe_lt_coe, div_lt_div_iff_of_pos_right (by positivity)]; exact Nat.cast_lt
      rw [← Finset.sum_subset (Finset.range_mono (min_le_left K m))
          (fun k hk hnot ↦ indicator_of_notMem (fun hBk ↦ hnot (Finset.mem_range.mpr
            (lt_min (Finset.mem_range.mp hk) ((hB_iff k).mp hBk)))) _),
        Finset.sum_congr rfl fun k hk ↦ indicator_of_mem
          ((hB_iff k).mpr ((Finset.mem_range.mp hk).trans_le (min_le_right K m))) _,
        Finset.sum_range_sub (fun k ↦ hW.itoIntegral H (min t (g k)) ω),
        show g 0 = 0 by simp [g], min_zero]
      rcases le_total K m with hKm | hmK
      · rw [min_eq_left hKm, ht_min,
          stoppedProcess_eq_of_le (hm ▸ WithTop.coe_le_coe.mpr (hgt.trans (hg_mono hKm)))]
      · rw [min_eq_right hmK]; rcases le_total t (g m) with htgm | hgmt
        · rw [min_eq_left htgm, stoppedProcess_eq_of_le (hm ▸ WithTop.coe_le_coe.mpr htgm)]
        · rw [min_eq_right hgmt, stoppedProcess_eq_of_ge (hm ▸ WithTop.coe_le_coe.mpr hgmt), hm]
          rfl
  rw [htel, show hW.itoIntegral H 0 ω = 0 from hI0, sub_zero]

/-- **Stopping-time consistency of the Brownian Itô integral**: for `H ∈ BrownianIntegrable ℱ P`
and any `ℱ`-stopping time `τ`, the integral of `H` cut off after `τ` is `P`-indistinguishable
from `stoppedProcess (hW.itoIntegral H) τ`. -/
theorem itoIntegral_ite_le_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    hW.itoIntegral (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0) ≡ᵐ[P]
      stoppedProcess (hW.itoIntegral H) τ := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Hτ : ℝ≥0 → Ω → ℝ := fun u ω ↦ if (u : WithTop ℝ≥0) ≤ τ ω then H u ω else 0
  have hHτ : BrownianIntegrable ℱ P Hτ := hH.ite_le hτ
  rw [indist_iff_forall_ae_eq (hW.ae_continuous_itoIntegral hc hHτ)
    ((hW.ae_continuous_itoIntegral hc hH).mono fun _ hω ↦ continuous_stoppedProcess hω τ)]; intro t
  let Hd (d : ℕ) : ℝ≥0 → Ω → ℝ :=
    fun u ω ↦ if (u : WithTop ℝ≥0) ≤ dyadicCeilTime d (τ ω) then H u ω else 0
  have hHd (d : ℕ) : BrownianIntegrable ℱ P (Hd d) := hH.ite_le (hτ.dyadicCeilTime d)
  have hm_d (d : ℕ) : MemLp (Function.uncurry (Hd d - Hτ)) 2 ((timeMeasure t).prod P) := by
    simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] using
      ((hHd d).sub hHτ).memLp t
  have hl2 : Tendsto (fun d ↦ eLpNorm (hW.itoIntegral (Hd d) t - hW.itoIntegral Hτ t) 2 P)
      atTop (𝓝 0) := by
    have hdiff_eq (d : ℕ) : eLpNorm (hW.itoIntegral (Hd d) t - hW.itoIntegral Hτ t) 2 P =
        eLpNorm (Function.uncurry (Hd d - Hτ)) 2 ((timeMeasure t).prod P) := by
      rw [← hW.eLpNorm_itoIntegral_eq hc ((hHd d).sub hHτ) t]
      exact eLpNorm_congr_ae ((hW.itoIntegral_sub_indist hc (hHd d) hHτ).ae_eq_eval t).symm
    simp_rw [hdiff_eq]; refine tendsto_eLpNorm_two_zero_of_tendsto_integral_sq hm_d ?_
    rw [show (0 : ℝ) = ∫ _ : ℝ≥0 × Ω, (0 : ℝ) ∂((timeMeasure t).prod P) by simp]
    refine tendsto_integral_of_dominated_convergence (fun p ↦ (H p.1 p.2) ^ 2)
      (fun d ↦ (hm_d d).integrable_sq.aestronglyMeasurable)
      (by simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def, Function.uncurry_def]
        using (hH.memLp t).integrable_sq)
      (fun d ↦ .of_forall fun p ↦ ?_) (.of_forall fun p ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Function.uncurry, Pi.sub_apply, Hd, Hτ]
      by_cases h1 : (p.1 : WithTop ℝ≥0) ≤ dyadicCeilTime d (τ p.2) <;>
        by_cases h2 : (p.1 : WithTop ℝ≥0) ≤ τ p.2
      · rw [ite_eq_left h1, ite_eq_left h2, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [ite_eq_left h1, ite_eq_right h2, sub_zero]
      · exact absurd (h2.trans (le_dyadicCeilTime d (τ p.2))) h1
      · rw [ite_eq_right h1, ite_eq_right h2, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
    · dsimp only [Function.uncurry, Pi.sub_apply, Hd, Hτ]
      by_cases h2 : (p.1 : WithTop ℝ≥0) ≤ τ p.2
      · exact tendsto_const_nhds.congr fun d ↦ by
          rw [ite_eq_left (h2.trans (le_dyadicCeilTime d (τ p.2))), ite_eq_left h2,
            sub_self, zero_pow two_ne_zero]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_dyadicCeilTime (τ p.2)).eventually
          (Iio_mem_nhds (lt_of_not_ge h2))] with d hd
        rw [ite_eq_right (not_le_of_gt hd), ite_eq_right h2, sub_self, zero_pow two_ne_zero]
  obtain ⟨φ, hφ, hae_sub⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (two_ne_zero : (2 : ℝ≥0∞) ≠ 0) hl2).exists_seq_tendsto_ae
  filter_upwards [hae_sub, hW.ae_continuous_itoIntegral hc hH,
    ae_all_iff.mpr fun m ↦ itoIntegral_dyadicCeilTime_ae_eq hW hc hH hτ (φ m) t]
    with ω hsub hcont hd_eq
  exact tendsto_nhds_unique hsub
    (((tendsto_stoppedProcess_dyadicCeilTime (hW.itoIntegral H) τ t ω
      hcont.continuousAt.continuousWithinAt).comp hφ.tendsto_atTop).congr fun m ↦ (hd_eq m).symm)

/-- **Stopped Brownian Itô integral identity**: stopping `hW.itoIntegral H` at any `ℱ`-stopping
time `τ` is `P`-indistinguishable from the Itô integral of `H` restricted to `⟦0, τ⟧`. -/
theorem stoppedProcess_itoIntegral_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) : stoppedProcess (hW.itoIntegral H) τ ≡ᵐ[P]
      hW.itoIntegral (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0) :=
  (hW.itoIntegral_ite_le_indist hc hH hτ).symm

/-- **Almost-everywhere pathwise locality of the Brownian Itô integral**: outside one `P`-null
set, `hW.itoIntegral H` vanishes at time `t` on every path `ω` along which `H · ω = 0`
`nnvolume`-almost everywhere on `Ioc 0 t`. -/
theorem itoIntegral_eq_zero_on_ae_event (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (∀ᵐ s ∂(nnvolume.restrict (Ioc 0 t)), H s ω = 0) → hW.itoIntegral H t ω = 0 := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let c (k : ℕ) : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0)⁻¹
  have hc_pos (k : ℕ) : 0 < c k := by dsimp [c]; positivity
  choose σ hσ hσ_ae using fun k ↦
    hH.locallyBrownianIntegrable.exists_isStoppingTime_accumulatedEnergy_le (hc_pos k)
  let Hk (k : ℕ) : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ σ k ω then H s ω else 0
  have hHk (k : ℕ) : BrownianIntegrable ℱ P (Hk k) := hH.ite_le (hσ k)
  have hsq_le (k : ℕ) : ∫ ω, (hW.itoIntegral (Hk k) t ω) ^ 2 ∂P ≤ (c k : ℝ) := by
    rw [hW.integral_sq_itoIntegral hc (hHk k) t]
    have haesm := ((hHk k).memLp t).integrable_sq.aestronglyMeasurable
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] at haesm
    rw [← ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _), ofReal_integral_eq_lintegral_ofReal
        (by simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def, Function.uncurry_def]
          using ((hHk k).memLp t).integrable_sq) (.of_forall fun _ ↦ sq_nonneg _),
      lintegral_prod_symm (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal ((Hk k p.1 p.2) ^ 2))
        haesm.aemeasurable.ennreal_ofReal]
    refine (lintegral_mono_ae (g := fun _ ↦ (c k : ℝ≥0∞)) ((hσ_ae k).mono fun ω hω ↦ ?_)).trans_eq
      (by rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_coe_nnreal])
    rw [timeMeasure_def, ← nnvolume_def]
    refine (setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_).trans_le (hω.1 t)
    rw [← Real.eNorm_eq_ofReal (sq_nonneg _), eNorm_pow]
  have hl2 : Tendsto (fun k ↦ eLpNorm (hW.itoIntegral (Hk k) t - 0) 2 P) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_two_zero_of_tendsto_integral_sq
      (fun k ↦ by simpa using hW.memLp_itoIntegral hc (hHk k) t) ?_
    simp_rw [Pi.sub_apply, Pi.zero_apply, sub_zero]
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsq_le
      (by simpa [c, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨φ, -, hae_sub⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (two_ne_zero : (2 : ℝ≥0∞) ≠ 0) hl2).exists_seq_tendsto_ae
  filter_upwards [hae_sub, ae_all_iff.mpr hσ_ae,
    ae_all_iff.mpr fun m ↦ (hW.itoIntegral_ite_le_indist hc hH (hσ (φ m))).ae_eq_eval t]
    with ω hsub hσ_ω hstop_eq hzero_ae
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun m ↦ by
    rw [hstop_eq m, stoppedProcess_eq_of_le ((hσ_ω (φ m)).2 t hzero_ae).le]) hsub

/-- **Pathwise locality of the Brownian Itô integral**: outside one `P`-null set,
`hW.itoIntegral H` vanishes at time `t` on every path `ω` along which `H · ω = 0` on `Ioc 0 t`. -/
theorem itoIntegral_eq_zero_on_event_ae (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (∀ s ∈ Ioc 0 t, H s ω = 0) → hW.itoIntegral H t ω = 0 :=
  (hW.itoIntegral_eq_zero_on_ae_event hc hH t).mono fun _ hω hzero ↦
    hω ((ae_restrict_mem measurableSet_Ioc).mono hzero)

/-- Replacing the driving Brownian motion `W` by a `P`-indistinguishable filtered Brownian
motion `W'` leaves `itoIntegral H` unchanged up to `P`-indistinguishability. -/
theorem itoIntegral_congr_driver_indist {W' : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hW' : IsFilteredPreBrownianReal ℱ W' P) (hc' : ∀ᵐ ω ∂P, Continuous (fun t ↦ W' t ω))
    (hWW' : W ≡ᵐ[P] W') (hH : BrownianIntegrable ℱ P H) :
    hW.itoIntegral H ≡ᵐ[P] hW'.itoIntegral H := by
  symm; refine hW.indist_of_isBrownianItoIntegral hc hH (isBrownianItoIntegral_iff.mpr ?_)
  have hI' := hW'.isBrownianItoIntegral_itoIntegral hc' hH
  exact ⟨hI'.martingale, hI'.isStronglyPredictable, hI'.ae_continuous, hI'.memLp,
    fun t n τ a hτ ha ha₂ herr ↦ (hI'.tendsto_simpleGains t n τ a hτ ha ha₂ herr).congr
      fun _ ↦ eLpNorm_congr_ae (hWW'.mono fun _ hω ↦ by simp [simpleGains_def, hω])⟩

end TauCeti.Probability.IsFilteredPreBrownianReal

end
end
