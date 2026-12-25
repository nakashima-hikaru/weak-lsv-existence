module

public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.BrownianMotion.Integral.Integrable
public import TauCeti.Probability.Finance.SimpleStrategy.Basic
public import TauCeti.Probability.Process.TimeMeasure

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Martingale.ContinuousLimit

/-!
# Characterization, Construction, and Calculus of the Brownian Itô Integral

This module defines and constructs the continuous-time Brownian Itô stochastic integral on raw
filtrations without right-continuity or null-completion hypotheses, and develops its core calculus:
1. Predicate characterization `ProbabilityTheory.IsBrownianItoIntegral`, projection API, and
   uniqueness up to indistinguishability (`ProbabilityTheory.IsBrownianItoIntegral.indist`).
2. Existence and canonical choice (`TauCeti.Probability.IsFilteredPreBrownianReal.itoIntegral`),
   martingale, strong predictability, path continuity, and `L²(P)` integrability properties.
3. Exact Brownian Itô isometry (`eLpNorm_itoIntegral_eq`, `integral_sq_itoIntegral`), bilinear
   covariance (`integral_mul_itoIntegral`), zero expectation, simple-holding and constant-integrand
   evaluations, linearity, product-a.e. congruence, conditional increment orthogonality, increment
   second-moment identity, and deterministic horizon stopping (`itoIntegral_indicator_Iic_indist`).

## Main declarations

* `ProbabilityTheory.IsBrownianItoIntegral`, `ProbabilityTheory.isBrownianItoIntegral_iff`,
  `ProbabilityTheory.IsBrownianItoIntegral.indist`
* `TauCeti.Probability.IsFilteredPreBrownianReal.exists_isBrownianItoIntegral`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.itoIntegral`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.eLpNorm_itoIntegral_eq`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.integral_sq_itoIntegral`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.integral_mul_itoIntegral`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.integral_sq_itoIntegral_sub`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.condExp_sq_itoIntegral_sub`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.itoIntegral_add_indist`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.itoIntegral_const_mul_indist`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.itoIntegral_sub_indist`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.itoIntegral_congr_indist`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.itoIntegral_indicator_Iic_indist`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

private lemma eLpNorm_eq_of_tendsto_sub {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : ℕ → α → ℝ} {f_lim : α → ℝ} {g : ℕ → β → ℝ} {g_lim : β → ℝ}
    (hf : ∀ m, MemLp (f m) 2 μ) (hf_lim : MemLp f_lim 2 μ)
    (hg : ∀ m, MemLp (g m) 2 ν) (hg_lim : MemLp g_lim 2 ν)
    (hiso : ∀ m, eLpNorm (f m) 2 μ = eLpNorm (g m) 2 ν)
    (htf : Tendsto (fun m ↦ eLpNorm (f m - f_lim) 2 μ) atTop (𝓝 0))
    (htg : Tendsto (fun m ↦ eLpNorm (g m - g_lim) 2 ν) atTop (𝓝 0)) :
    eLpNorm f_lim 2 μ = eLpNorm g_lim 2 ν := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have hlim : ‖hf_lim.toLp f_lim‖ = ‖hg_lim.toLp g_lim‖ := tendsto_nhds_unique
    (((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf f_lim hf_lim).mpr htf).norm)
    (by simpa only [Lp.norm_toLp, hiso] using
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg g_lim hg_lim).mpr htg).norm)
  rw [Lp.norm_toLp, Lp.norm_toLp] at hlim
  exact (ENNReal.toReal_eq_toReal_iff' hf_lim.eLpNorm_ne_top hg_lim.eLpNorm_ne_top).mp hlim

private lemma exists_seq_simpleHolding_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) :
    ∃ (n : ℕ → ℕ) (τ : ℕ → ℕ → ℝ≥0) (a : ℕ → ℕ → Ω → ℝ),
      (∀ m, MonotoneOn (τ m) (Set.Iic (n m))) ∧
      (∀ m j, j < n m → StronglyMeasurable[ℱ (τ m j)] (a m j)) ∧
      (∀ m j, j < n m → MemLp (a m j) 2 P) ∧
      ∀ T : ℝ≥0, Tendsto (fun m ↦ eLpNorm
        (fun p ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2) 2
          ((timeMeasure T).prod P)) atTop (𝓝 0) := by
  obtain ⟨n, τ, a, C, -, hτ, ha, hb, herr⟩ := hH.exists_seq_simpleHolding_tendsto_eLpNorm
  exact ⟨n, τ, a, fun m ↦ (hτ m).monotoneOn, ha,
    fun m j hj ↦ MemLp.of_bound ((ha m j hj).mono (ℱ.le _)).aestronglyMeasurable (C m)
      (.of_forall fun ω ↦ hb m j hj ω), herr⟩

private lemma clippedHeight_props {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {τ : ℕ → ℝ≥0} {n j : ℕ} {a : ℕ → Ω → ℝ} (hj : j < n)
    (ha : ∀ i < n, StronglyMeasurable[ℱ (τ i)] (a i)) (ha₂ : ∀ i < n, MemLp (a i) 2 P)
    (t : ℝ≥0) : StronglyMeasurable[ℱ (min (τ j) t)] (fun ω ↦ if τ j ≤ t then a j ω else 0) ∧
      MemLp (fun ω ↦ if τ j ≤ t then a j ω else 0) 2 P := by
  by_cases hjt : τ j ≤ t
  · rw [show (fun ω ↦ if τ j ≤ t then a j ω else 0) = a j by
      ext ω; exact ite_eq_left_iff.mpr fun h ↦ absurd hjt h, min_eq_left hjt]
    exact ⟨ha j hj, ha₂ j hj⟩
  · rw [show (fun ω ↦ if τ j ≤ t then a j ω else 0) = 0 by
      ext ω; exact ite_eq_right_iff.mpr fun h ↦ absurd h hjt]
    exact ⟨stronglyMeasurable_zero, MemLp.zero⟩

/-! ### Predicate characterization and uniqueness of the Brownian Itô integral -/

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `IsBrownianItoIntegral ℱ W P H I` characterizes `I : ℝ≥0 → Ω → ℝ` as a continuous strongly
predictable `L²(P)` martingale representing `∫₀^· H_s dW_s` via `L²` convergence of `simpleGains`
for every `L²((timeMeasure t).prod P)`-approximating sequence of `L²(P)` simple holdings. -/
def IsBrownianItoIntegral (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (H I : ℝ≥0 → Ω → ℝ) : Prop :=
  Martingale I ℱ P ∧ IsStronglyPredictable ℱ I ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ I t ω)) ∧ (∀ t : ℝ≥0, MemLp (I t) 2 P) ∧
    ∀ (t : ℝ≥0) (n : ℕ → ℕ) (τ : ℕ → ℕ → ℝ≥0) (a : ℕ → ℕ → Ω → ℝ),
      (∀ m, MonotoneOn (τ m) (Set.Iic (n m))) →
      (∀ m j, j < n m → StronglyMeasurable[ℱ (τ m j)] (a m j)) →
      (∀ m j, j < n m → MemLp (a m j) 2 P) →
      Tendsto (fun m ↦ eLpNorm
        (fun p ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2) 2
          ((timeMeasure t).prod P)) atTop (𝓝 0) →
      Tendsto (fun m ↦ eLpNorm (simpleGains (τ m) (n m) (a m) W t - I t) 2 P) atTop (𝓝 0)

/-- Definitional `↔` characterization of `IsBrownianItoIntegral`. -/
@[simp, grind =]
theorem isBrownianItoIntegral_iff {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {H I : ℝ≥0 → Ω → ℝ} : IsBrownianItoIntegral ℱ W P H I ↔
      Martingale I ℱ P ∧ IsStronglyPredictable ℱ I ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ I t ω)) ∧ (∀ t : ℝ≥0, MemLp (I t) 2 P) ∧
        ∀ (t : ℝ≥0) (n : ℕ → ℕ) (τ : ℕ → ℕ → ℝ≥0) (a : ℕ → ℕ → Ω → ℝ),
          (∀ m, MonotoneOn (τ m) (Set.Iic (n m))) →
          (∀ m j, j < n m → StronglyMeasurable[ℱ (τ m j)] (a m j)) →
          (∀ m j, j < n m → MemLp (a m j) 2 P) →
          Tendsto (fun m ↦ eLpNorm (fun p ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2) 2
            ((timeMeasure t).prod P)) atTop (𝓝 0) →
          Tendsto (fun m ↦ eLpNorm (simpleGains (τ m) (n m) (a m) W t - I t) 2 P) atTop (𝓝 0) :=
  Iff.rfl

/-- Extract the martingale property from `IsBrownianItoIntegral`. -/
theorem IsBrownianItoIntegral.martingale {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {H I : ℝ≥0 → Ω → ℝ} (h : IsBrownianItoIntegral ℱ W P H I) : Martingale I ℱ P := h.1

/-- Extract strong predictability from `IsBrownianItoIntegral`. -/
theorem IsBrownianItoIntegral.isStronglyPredictable {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {H I : ℝ≥0 → Ω → ℝ} (h : IsBrownianItoIntegral ℱ W P H I) :
    IsStronglyPredictable ℱ I := h.2.1

/-- Extract almost-sure path continuity from `IsBrownianItoIntegral`. -/
theorem IsBrownianItoIntegral.ae_continuous {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {H I : ℝ≥0 → Ω → ℝ} (h : IsBrownianItoIntegral ℱ W P H I) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ I t ω) := h.2.2.1

/-- Extract fixed-time `L²(P)` integrability from `IsBrownianItoIntegral`. -/
theorem IsBrownianItoIntegral.memLp {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {H I : ℝ≥0 → Ω → ℝ} (h : IsBrownianItoIntegral ℱ W P H I) (t : ℝ≥0) :
    MemLp (I t) 2 P := h.2.2.2.1 t

/-- Extract fixed-time `L²(P)` convergence along approximating simple holdings. -/
theorem IsBrownianItoIntegral.tendsto_simpleGains {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {H I : ℝ≥0 → Ω → ℝ} (h : IsBrownianItoIntegral ℱ W P H I)
    (t : ℝ≥0) (n : ℕ → ℕ) (τ : ℕ → ℕ → ℝ≥0) (a : ℕ → ℕ → Ω → ℝ)
    (hτ : ∀ m, MonotoneOn (τ m) (Set.Iic (n m)))
    (ha : ∀ m j, j < n m → StronglyMeasurable[ℱ (τ m j)] (a m j))
    (ha₂ : ∀ m j, j < n m → MemLp (a m j) 2 P)
    (ht : Tendsto (fun m ↦ eLpNorm (fun p ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2) 2
      ((timeMeasure t).prod P)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ eLpNorm (simpleGains (τ m) (n m) (a m) W t - I t) 2 P) atTop (𝓝 0) :=
  h.2.2.2.2 t n τ a hτ ha ha₂ ht

/-- **Uniqueness up to indistinguishability** of the Brownian Itô integral. -/
theorem IsBrownianItoIntegral.indist {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {H I₁ I₂ : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P) (hH : BrownianIntegrable ℱ P H)
    (h₁ : IsBrownianItoIntegral ℱ W P H I₁) (h₂ : IsBrownianItoIntegral ℱ W P H I₂) :
    I₁ ≡ᵐ[P] I₂ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [indist_iff_forall_ae_eq h₁.ae_continuous h₂.ae_continuous]; intro t
  obtain ⟨n, τ, a, hτ, ha, ha₂, herr⟩ := exists_seq_simpleHolding_memLp hH
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hW.memLp_simpleGains (hτ m) (ha m) (ha₂ m) t) (h₁.memLp t) (h₂.memLp t)
    (h₁.tendsto_simpleGains t n τ a hτ ha ha₂ (herr t))
    (h₂.tendsto_simpleGains t n τ a hτ ha ha₂ (herr t))

end ProbabilityTheory

/-! ### Existence, canonical construction, isometry, linearity, and horizon stopping -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section ItoIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {H K : ℝ≥0 → Ω → ℝ}

/-- **Existence of the continuous-time Brownian Itô integral** on a raw filtration. -/
theorem exists_isBrownianItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) :
    ∃ I : ℝ≥0 → Ω → ℝ, IsBrownianItoIntegral ℱ W P H I := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  obtain ⟨n, τ, a, hτ, ha, ha₂, herr⟩ := exists_seq_simpleHolding_memLp hH
  let M (m : ℕ) : ℝ≥0 → Ω → ℝ := simpleGains (τ m) (n m) (a m) W
  have hM_mem (m : ℕ) (t : ℝ≥0) : MemLp (M m t) 2 P := hW.memLp_simpleGains (hτ m) (ha m) (ha₂ m) t
  have htri (t : ℝ≥0) (k₁ k₂ : ℕ) (ρ₁ ρ₂ : ℕ → ℝ≥0) (c₁ c₂ : ℕ → Ω → ℝ) :
      eLpNorm (fun p ↦ simpleHolding ρ₁ k₁ c₁ p.1 p.2 - simpleHolding ρ₂ k₂ c₂ p.1 p.2) 2
          ((timeMeasure t).prod P) ≤
        eLpNorm (fun p ↦ simpleHolding ρ₁ k₁ c₁ p.1 p.2 - H p.1 p.2) 2 ((timeMeasure t).prod P) +
        eLpNorm (fun p ↦ simpleHolding ρ₂ k₂ c₂ p.1 p.2 - H p.1 p.2) 2
          ((timeMeasure t).prod P) := by
    rw [show (fun p : ℝ≥0 × Ω ↦ simpleHolding ρ₁ k₁ c₁ p.1 p.2 - simpleHolding ρ₂ k₂ c₂ p.1 p.2) =
      (Function.uncurry (simpleHolding ρ₁ k₁ c₁) - Function.uncurry H) -
        (Function.uncurry (simpleHolding ρ₂ k₂ c₂) - Function.uncurry H) by
      ext ⟨u, ω⟩; simp only [Pi.sub_apply, Function.uncurry_apply_pair]; ring]
    exact eLpNorm_sub_le one_le_two
  have hM_cauchy (t : ℝ≥0) : CauchySeq (fun m ↦ (hM_mem m t).toLp (M m t)) := by
    rw [EMetric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := ((tendsto_order.mp (herr t)).2 (ε / 2)
      (ENNReal.half_pos hε.ne')).exists_forall_of_atTop
    refine ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
    rw [Lp.edist_toLp_toLp,
      hW.eLpNorm_simpleGains_sub_eq (hτ m₁) (hτ m₂) (ha m₁) (ha m₂) (ha₂ m₁) (ha₂ m₂) t]
    exact (htri t (n m₁) (n m₂) (τ m₁) (τ m₂) (a m₁) (a m₂)).trans_lt
      ((ENNReal.add_lt_add (hN m₁ hm₁) (hN m₂ hm₂)).trans_eq (ENNReal.add_halves ε))
  obtain ⟨I, hImart, hIpred, hIlim, -, ⟨_, -, hIpath⟩⟩ :=
    exists_continuous_martingale_of_cauchySeq_Lp
      (fun m ↦ hW.martingale_simpleGains (hτ m) (ha m) (ha₂ m))
      (fun _ ↦ ae_continuous_simpleGains hc) hM_mem hM_cauchy
  refine ⟨I, hImart, hIpred, hIpath.mono fun ω hω ↦ hω.1, fun t ↦ (hIlim t).1,
    fun t n' τ' a' hτ' ha' ha₂' ht' ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (ht'.add (herr t)).add (hIlim t).2) (fun _ ↦ zero_le) fun m ↦ ?_
  calc eLpNorm (simpleGains (τ' m) (n' m) (a' m) W t - I t) 2 P
      ≤ eLpNorm (simpleGains (τ' m) (n' m) (a' m) W t - M m t) 2 P +
          eLpNorm (M m t - I t) 2 P := by
        rw [show simpleGains (τ' m) (n' m) (a' m) W t - I t =
          (simpleGains (τ' m) (n' m) (a' m) W t - M m t) + (M m t - I t) by
          ext ω; simp only [Pi.sub_apply, Pi.add_apply]; ring]
        exact eLpNorm_add_le one_le_two
    _ = eLpNorm (fun p ↦ simpleHolding (τ' m) (n' m) (a' m) p.1 p.2 -
          simpleHolding (τ m) (n m) (a m) p.1 p.2) 2 ((timeMeasure t).prod P) +
          eLpNorm (M m t - I t) 2 P := by
        rw [hW.eLpNorm_simpleGains_sub_eq (hτ' m) (hτ m) (ha' m) (ha m) (ha₂' m) (ha₂ m) t]
    _ ≤ _ := add_le_add_left (htri t (n' m) (n m) (τ' m) (τ m) (a' m) (a m)) _

/-- **The continuous-time Brownian Itô stochastic integral** `∫₀^· H_s dW_s` (defaulting to `0`
outside the domain where `W` has a.s. continuous paths and `BrownianIntegrable ℱ P H` holds). -/
noncomputable def itoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (H : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := by
  classical
  exact if h : (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧ BrownianIntegrable ℱ P H then
    (hW.exists_isBrownianItoIntegral h.1 h.2).choose
  else 0

/-- Definitional unfolding lemma for `IsFilteredPreBrownianReal.itoIntegral`. -/
theorem itoIntegral_def (hW : IsFilteredPreBrownianReal ℱ W P) (H : ℝ≥0 → Ω → ℝ) :
    hW.itoIntegral H = by
      classical
      exact if h : (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧ BrownianIntegrable ℱ P H then
        (hW.exists_isBrownianItoIntegral h.1 h.2).choose
      else 0 := by
  rfl

/-- `hW.itoIntegral H` satisfies `IsBrownianItoIntegral ℱ W P H`. -/
theorem isBrownianItoIntegral_itoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) :
    IsBrownianItoIntegral ℱ W P H (hW.itoIntegral H) := by
  classical
  have heq : hW.itoIntegral H = (hW.exists_isBrownianItoIntegral hc hH).choose := by
    rw [itoIntegral_def]; exact dite_eq_left ⟨hc, hH⟩
  rw [heq]; exact (hW.exists_isBrownianItoIntegral hc hH).choose_spec

/-- Uniqueness: any `I` satisfying `IsBrownianItoIntegral ℱ W P H I` is indistinguishable from
`hW.itoIntegral H`. -/
theorem indist_of_isBrownianItoIntegral {I : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (hI : IsBrownianItoIntegral ℱ W P H I) :
    I ≡ᵐ[P] hW.itoIntegral H :=
  hI.indist hW hH (hW.isBrownianItoIntegral_itoIntegral hc hH)

/-- `hW.itoIntegral H` is a martingale on `(ℱ, P)`. -/
theorem martingale_itoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) :
    Martingale (hW.itoIntegral H) ℱ P :=
  (hW.isBrownianItoIntegral_itoIntegral hc hH).martingale

/-- `hW.itoIntegral H` is strongly predictable for the raw filtration `ℱ`. -/
theorem isStronglyPredictable_itoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) :
    IsStronglyPredictable ℱ (hW.itoIntegral H) :=
  (hW.isBrownianItoIntegral_itoIntegral hc hH).isStronglyPredictable

/-- Almost every sample path of `hW.itoIntegral H` is continuous on `ℝ≥0`. -/
theorem ae_continuous_itoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ hW.itoIntegral H t ω) :=
  (hW.isBrownianItoIntegral_itoIntegral hc hH).ae_continuous

/-- Each marginal `hW.itoIntegral H t` belongs to `L²(P)`. -/
theorem memLp_itoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    MemLp (hW.itoIntegral H t) 2 P :=
  (hW.isBrownianItoIntegral_itoIntegral hc hH).memLp t

/-- **The Brownian Itô isometry (`eLpNorm` form).** -/
theorem eLpNorm_itoIntegral_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    eLpNorm (hW.itoIntegral H t) 2 P =
      eLpNorm (Function.uncurry H) 2 ((timeMeasure t).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨n, τ, a, hτ, ha, ha₂, herr⟩ := exists_seq_simpleHolding_memLp hH
  exact eLpNorm_eq_of_tendsto_sub
    (fun m ↦ hW.memLp_simpleGains (hτ m) (ha m) (ha₂ m) t) (hW.memLp_itoIntegral hc hH t)
    (fun m ↦ (brownianIntegrable_simpleHolding (ha m) (ha₂ m)).memLp_timeMeasure t)
    (hH.memLp_timeMeasure t) (fun m ↦ hW.eLpNorm_simpleGains_eq (hτ m) (ha m) (ha₂ m) t)
    ((hW.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains t n τ a hτ ha ha₂ (herr t))
    (herr t)

/-- **The Brownian Itô isometry (second-moment form).** -/
theorem integral_sq_itoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    ∫ ω, (hW.itoIntegral H t ω) ^ 2 ∂P = ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) :=
  (eLpNorm_two_eq_iff_integral_sq_eq (hW.memLp_itoIntegral hc hH t)
    (hH.memLp_timeMeasure t)).mp (hW.eLpNorm_itoIntegral_eq hc hH t)

/-- At time `0`, `hW.itoIntegral H 0` vanishes `P`-almost everywhere. -/
theorem itoIntegral_zero_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) :
    hW.itoIntegral H 0 =ᵐ[P] 0 :=
  (eLpNorm_eq_zero_iff two_ne_zero).mp (by
    rw [hW.eLpNorm_itoIntegral_eq hc hH 0, timeMeasure_zero, Measure.zero_prod,
      eLpNorm_measure_zero])

/-- Every Brownian Itô integral has expectation zero at every time `t`. -/
theorem integral_itoIntegral_eq_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    ∫ ω, hW.itoIntegral H t ω ∂P = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hset := (hW.martingale_itoIntegral hc hH).setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t)
    MeasurableSet.univ
  rw [Measure.restrict_univ] at hset
  rw [← hset, integral_congr_ae (hW.itoIntegral_zero_ae_eq hc hH)]; simp

/-- On a square-integrable left-measurable simple holding, `hW.itoIntegral` agrees with
`simpleGains` up to indistinguishability. -/
theorem itoIntegral_simpleHolding_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    (hτ : MonotoneOn τ (Set.Iic n)) (ha : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) :
    hW.itoIntegral (simpleHolding τ n a) ≡ᵐ[P] simpleGains τ n a W := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi := brownianIntegrable_simpleHolding ha ha₂
  rw [indist_iff_forall_ae_eq (hW.ae_continuous_itoIntegral hc hbi) (ae_continuous_simpleGains hc)]
  intro t
  exact ae_eq_of_tendsto_eLpNorm_two (fun _ ↦ hW.memLp_simpleGains hτ ha ha₂ t)
    (hW.memLp_itoIntegral hc hbi t) (hW.memLp_simpleGains hτ ha ha₂ t)
    ((hW.isBrownianItoIntegral_itoIntegral hc hbi).tendsto_simpleGains t
      (fun _ ↦ n) (fun _ ↦ τ) (fun _ ↦ a) (fun _ ↦ hτ) (fun _ ↦ ha) (fun _ ↦ ha₂) (by simp))
    (by simp)

/-- The Brownian Itô integral of `0` is indistinguishable from `0`. -/
theorem itoIntegral_zero_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) : hW.itoIntegral 0 ≡ᵐ[P] 0 := by
  have h := hW.itoIntegral_simpleHolding_indist hc (τ := fun _ ↦ 0) (n := 0) (a := fun _ _ ↦ 0)
    (fun _ _ _ _ _ ↦ le_rfl) (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
    (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
  rwa [show simpleHolding (fun _ ↦ (0 : ℝ≥0)) 0 (fun _ _ ↦ (0 : ℝ)) = 0 by
      ext t ω; simp [simpleHolding_def],
    show simpleGains (fun _ ↦ (0 : ℝ≥0)) 0 (fun _ _ ↦ (0 : ℝ)) W = 0 by
      ext t ω; simp [simpleGains_def]] at h

/-- The Brownian Itô integral of an `ℱ 0`-measurable `L²(P)` constant `ξ` is `ξ * (W · - W 0)`. -/
theorem itoIntegral_const_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {ξ : Ω → ℝ}
    (hξ : StronglyMeasurable[ℱ 0] ξ) (hξ₂ : MemLp ξ 2 P) :
    hW.itoIntegral (fun _ ω ↦ ξ ω) ≡ᵐ[P] fun t ω ↦ ξ ω * (W t ω - W 0 ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hconst := (brownianIntegrable_const_iff (P := P)).mpr ⟨hξ, hξ₂⟩
  have hcont_rhs : ∀ᵐ ω ∂P, Continuous (fun t ↦ ξ ω * (W t ω - W 0 ω)) := by
    filter_upwards [hc] with ω hω; fun_prop
  rw [indist_iff_forall_ae_eq (hW.ae_continuous_itoIntegral hc hconst) hcont_rhs]; intro t
  let τ (m j : ℕ) : ℝ≥0 := if j = 0 then 0 else m + 1
  have hτ (m : ℕ) : MonotoneOn (τ m) (Set.Iic 1) := fun _ _ _ _ hij ↦ by
    dsimp [τ]; split_ifs with h1 h2 h2 <;> [exact le_rfl; exact zero_le; omega; exact le_rfl]
  have ha (m j : ℕ) (hj : j < 1) : StronglyMeasurable[ℱ (τ m j)] ξ := by
    obtain rfl := Nat.lt_one_iff.mp hj; simpa [τ] using hξ
  obtain ⟨N, hN⟩ := exists_nat_ge t
  have hnull : ((timeMeasure t).prod P) ((Set.Ioc 0 t)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
      Set.compl_inter_self, measure_empty, zero_mul]
  have herr : Tendsto (fun m ↦ eLpNorm
      (fun p ↦ simpleHolding (τ m) 1 (fun _ ↦ ξ) p.1 p.2 - ξ p.2) 2
        ((timeMeasure t).prod P)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun m hm ↦ by
      symm
      have htm : t ≤ (m : ℝ≥0) + 1 := (hN.trans (by exact_mod_cast hm)).trans le_self_add
      have hae0 : (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) 1 (fun _ ↦ ξ) p.1 p.2 - ξ p.2) =ᵐ[
          (timeMeasure t).prod P] 0 := by
        filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨u, ω⟩ hp
        have hu : u ∈ Set.Ioc 0 t := by simpa using hp
        have hu' : u ∈ Set.Ioc (τ m 0) (τ m 1) :=
          ⟨by simpa [τ] using hu.1, hu.2.trans (by simpa [τ] using htm)⟩
        change simpleHolding (τ m) 1 (fun _ ↦ ξ) u ω - ξ ω = 0
        rw [simpleHolding_of_mem_Ioc (hτ m) Nat.zero_lt_one hu', sub_self]
      change eLpNorm (fun p ↦ simpleHolding (τ m) 1 (fun _ ↦ ξ) p.1 p.2 - ξ p.2) 2
        ((timeMeasure t).prod P) = 0
      rw [eLpNorm_congr_ae hae0, eLpNorm_zero])
  have hlim2 : Tendsto (fun m ↦ eLpNorm
      (simpleGains (τ m) 1 (fun _ ↦ ξ) W t - fun ω ↦ ξ ω * (W t ω - W 0 ω)) 2 P) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with m hm; symm
    have htm : t ≤ (m : ℝ≥0) + 1 := (hN.trans (by exact_mod_cast hm)).trans le_self_add
    have heq_fn : simpleGains (τ m) 1 (fun _ ↦ ξ) W t = fun ω ↦ ξ ω * (W t ω - W 0 ω) := by
      ext ω; simp [simpleGains_def, τ, min_eq_right htm]
    simp [heq_fn]
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hW.memLp_simpleGains (hτ m) (ha m) (fun _ _ ↦ hξ₂) t)
    (hW.memLp_itoIntegral hc hconst t) (hW.memLp_mul_sub zero_le hξ hξ₂)
    ((hW.isBrownianItoIntegral_itoIntegral hc hconst).tendsto_simpleGains t
      (fun _ ↦ 1) τ (fun _ _ ↦ ξ) hτ ha (fun _ _ _ ↦ hξ₂) herr) hlim2

/-- The Brownian Itô integral of `1` is indistinguishable from `W`. -/
theorem itoIntegral_one_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) : hW.itoIntegral 1 ≡ᵐ[P] W := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine (hW.itoIntegral_const_indist hc stronglyMeasurable_const (memLp_const 1)).trans ?_
  filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω t; simp [hω]

/-- **Linearity (scalar multiplication) of the Brownian Itô integral** up to `≡ᵐ[P]`. -/
theorem itoIntegral_const_mul_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) (c : ℝ) :
    hW.itoIntegral (fun t ω ↦ c * H t ω) ≡ᵐ[P] fun t ω ↦ c * hW.itoIntegral H t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hcH := hH.const_mul c
  have hcr : ∀ᵐ ω ∂P, Continuous (fun t ↦ c * hW.itoIntegral H t ω) := by
    filter_upwards [hW.ae_continuous_itoIntegral hc hH] with ω hω; exact continuous_const.mul hω
  rw [indist_iff_forall_ae_eq (hW.ae_continuous_itoIntegral hc hcH) hcr]; intro t
  obtain ⟨n, τ, a, hτ, ha, ha₂, herr⟩ := exists_seq_simpleHolding_memLp hH
  let ca (m : ℕ) : ℕ → Ω → ℝ := c • a m
  have hca (m j : ℕ) (hj : j < n m) : StronglyMeasurable[ℱ (τ m j)] (ca m j) :=
    (ha m j hj).const_mul c
  have hca₂ (m j : ℕ) (hj : j < n m) : MemLp (ca m j) 2 P := (ha₂ m j hj).const_mul c
  have herr_c : Tendsto (fun m ↦ eLpNorm
      (fun p ↦ simpleHolding (τ m) (n m) (ca m) p.1 p.2 - c * H p.1 p.2) 2
        ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    have heq (m : ℕ) : (fun p : ℝ≥0 × Ω ↦
        simpleHolding (τ m) (n m) (ca m) p.1 p.2 - c * H p.1 p.2) =
        c • fun p ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2 := by
      ext ⟨u, ω⟩; simp only [ca, simpleHolding_smul, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [heq, eLpNorm_const_smul]
    simpa using ENNReal.Tendsto.const_mul (herr t) (Or.inr eNorm_ne_top)
  have ht2 : Tendsto (fun m ↦ eLpNorm
      (simpleGains (τ m) (n m) (ca m) W t - fun ω ↦ c * hW.itoIntegral H t ω) 2 P) atTop (𝓝 0) := by
    have heq (m : ℕ) : (simpleGains (τ m) (n m) (ca m) W t - fun ω ↦ c * hW.itoIntegral H t ω) =
        c • (simpleGains (τ m) (n m) (a m) W t - hW.itoIntegral H t) := by
      ext ω; simp only [ca, Pi.sub_apply, simpleGains_smul, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [heq, eLpNorm_const_smul]
    simpa using ENNReal.Tendsto.const_mul
      ((hW.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains t n τ a hτ ha ha₂ (herr t))
      (Or.inr eNorm_ne_top)
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hW.memLp_simpleGains (hτ m) (hca m) (hca₂ m) t)
    (hW.memLp_itoIntegral hc hcH t) ((hW.memLp_itoIntegral hc hH t).const_mul c)
    ((hW.isBrownianItoIntegral_itoIntegral hc hcH).tendsto_simpleGains t n τ ca hτ hca hca₂ herr_c)
    ht2

/-- **Linearity (subtraction) of the Brownian Itô integral** up to indistinguishability. -/
theorem itoIntegral_sub_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K) :
    hW.itoIntegral (H - K) ≡ᵐ[P] hW.itoIntegral H - hW.itoIntegral K := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hHK := hH.sub hK
  have hcr : ∀ᵐ ω ∂P, Continuous (fun t ↦ (hW.itoIntegral H - hW.itoIntegral K) t ω) := by
    filter_upwards [hW.ae_continuous_itoIntegral hc hH,
      hW.ae_continuous_itoIntegral hc hK] with ω h1 h2
    exact h1.sub h2
  rw [indist_iff_forall_ae_eq (hW.ae_continuous_itoIntegral hc hHK) hcr]; intro t
  obtain ⟨n₁, τ₁, a₁, hτ₁, ha₁, hL₁, herr₁⟩ := exists_seq_simpleHolding_memLp hH
  obtain ⟨n₂, τ₂, a₂, hτ₂, ha₂, hL₂, herr₂⟩ := exists_seq_simpleHolding_memLp hK
  choose n τ a _ hτ ha hL hhold using fun m ↦
    exists_simpleHolding_sub (ha₁ m) (ha₂ m) (hL₁ m) (hL₂ m)
  have herr_sub : Tendsto (fun m ↦ eLpNorm
      (fun p ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - (H - K) p.1 p.2) 2
        ((timeMeasure t).prod P)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (herr₁ t).add (herr₂ t)) (fun _ ↦ zero_le) fun m ↦ by
      rw [show (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - (H - K) p.1 p.2) =
        (Function.uncurry (simpleHolding (τ₁ m) (n₁ m) (a₁ m)) - Function.uncurry H) -
          (Function.uncurry (simpleHolding (τ₂ m) (n₂ m) (a₂ m)) - Function.uncurry K) by
        ext ⟨u, ω⟩; simp only [Pi.sub_apply, Function.uncurry_apply_pair, hhold m u ω]; ring]
      exact eLpNorm_sub_le one_le_two
  have hzero : Tendsto (fun m ↦
      eLpNorm (simpleGains (τ₁ m) (n₁ m) (a₁ m) W t - hW.itoIntegral H t) 2 P +
      eLpNorm (simpleGains (τ₂ m) (n₂ m) (a₂ m) W t - hW.itoIntegral K t) 2 P) atTop (𝓝 0) := by
    simpa using ((hW.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains t
        n₁ τ₁ a₁ hτ₁ ha₁ hL₁ (herr₁ t)).add
      ((hW.isBrownianItoIntegral_itoIntegral hc hK).tendsto_simpleGains t
        n₂ τ₂ a₂ hτ₂ ha₂ hL₂ (herr₂ t))
  have ht2 : Tendsto (fun m ↦ eLpNorm
      (simpleGains (τ m) (n m) (a m) W t - (hW.itoIntegral H - hW.itoIntegral K) t) 2 P)
        atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero (fun _ ↦ zero_le) fun m ↦ by
      have hgains (ω : Ω) := simpleGains_eq_sub_of_simpleHolding_eq_sub (hτ m).monotoneOn
        (hτ₁ m) (hτ₂ m) W t ω fun u _ ↦ hhold m u ω
      rw [show simpleGains (τ m) (n m) (a m) W t - (hW.itoIntegral H - hW.itoIntegral K) t =
        (simpleGains (τ₁ m) (n₁ m) (a₁ m) W t - hW.itoIntegral H t) -
          (simpleGains (τ₂ m) (n₂ m) (a₂ m) W t - hW.itoIntegral K t) by
        ext ω; simp only [Pi.sub_apply, hgains ω]; ring]
      exact eLpNorm_sub_le one_le_two
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hW.memLp_simpleGains (hτ m).monotoneOn (ha m) (hL m) t)
    (hW.memLp_itoIntegral hc hHK t)
    ((hW.memLp_itoIntegral hc hH t).sub (hW.memLp_itoIntegral hc hK t))
    ((hW.isBrownianItoIntegral_itoIntegral hc hHK).tendsto_simpleGains t
      n τ a (fun m ↦ (hτ m).monotoneOn) ha hL herr_sub) ht2

/-- **Linearity (addition) of the Brownian Itô integral** up to indistinguishability. -/
theorem itoIntegral_add_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K) :
    hW.itoIntegral (H + K) ≡ᵐ[P] hW.itoIntegral H + hW.itoIntegral K := by
  rw [show H + K = H - fun t ω ↦ -1 * K t ω by ext t ω; simp]
  refine (hW.itoIntegral_sub_indist hc hH (hK.const_mul (-1))).trans ?_
  filter_upwards [hW.itoIntegral_const_mul_indist hc hK (-1)] with ω hω t
  simp only [Pi.sub_apply, Pi.add_apply, hω t]; ring

/-- **Product-a.e. congruence of the Brownian Itô integral** up to indistinguishability. -/
theorem itoIntegral_congr_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (hK_pred : IsStronglyPredictable ℱ K)
    (heq : ∀ T : ℝ≥0, Function.uncurry H =ᵐ[(timeMeasure T).prod P] Function.uncurry K) :
    hW.itoIntegral H ≡ᵐ[P] hW.itoIntegral K := by
  have hK : BrownianIntegrable ℱ P K := hH.congr hK_pred fun T ↦ by
    simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] using heq T
  rw [indist_iff_forall_ae_eq (hW.ae_continuous_itoIntegral hc hH)
    (hW.ae_continuous_itoIntegral hc hK)]; intro t
  have hae_hk : Function.uncurry (H - K) =ᵐ[(timeMeasure t).prod P] 0 := by
    filter_upwards [heq t] with ⟨u, ω⟩ hp; change H u ω = K u ω at hp; simp [hp]
  have hae0 : hW.itoIntegral (H - K) t =ᵐ[P] 0 := (eLpNorm_eq_zero_iff two_ne_zero).mp (by
    rw [hW.eLpNorm_itoIntegral_eq hc (hH.sub hK) t, eLpNorm_congr_ae hae_hk, eLpNorm_zero])
  filter_upwards [(hW.itoIntegral_sub_indist hc hH hK).ae_eq_eval t, hae0] with ω hsub h0
  have hsub' : hW.itoIntegral (H - K) t ω = hW.itoIntegral H t ω - hW.itoIntegral K t ω := hsub
  have h0' : hW.itoIntegral (H - K) t ω = 0 := h0
  linarith

/-- **Bilinear covariance identity for the Brownian Itô integral.** -/
theorem integral_mul_itoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K) (t : ℝ≥0) :
    ∫ ω, hW.itoIntegral H t ω * hW.itoIntegral K t ω ∂P =
      ∫ p, H p.1 p.2 * K p.1 p.2 ∂((timeMeasure t).prod P) := by
  have h1 := hW.integral_sq_itoIntegral hc (hH.sub hK) t
  simp only [Pi.sub_apply] at h1
  exact integral_mul_eq_of_sq
    (hW.memLp_itoIntegral hc hH t) (hW.memLp_itoIntegral hc hK t)
    (hH.memLp_timeMeasure t) (hK.memLp_timeMeasure t)
    (hW.integral_sq_itoIntegral hc hH t) (hW.integral_sq_itoIntegral hc hK t)
    ((integral_congr_ae (((hW.itoIntegral_sub_indist hc hH hK).ae_eq_eval t).mono
      fun _ hω ↦ by simp [hω])).symm.trans h1)

/-- **Conditional orthogonality of Brownian Itô integral increments** (`s ≤ t`). -/
theorem condExp_sq_itoIntegral_sub (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H)
    {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω ↦ (hW.itoIntegral H t ω - hW.itoIntegral H s ω) ^ 2 | ℱ s] =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ (hW.itoIntegral H t ω') ^ 2 | ℱ s] ω - (hW.itoIntegral H s ω) ^ 2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let M := hW.itoIntegral H
  have hM : Martingale M ℱ P := hW.martingale_itoIntegral hc hH
  let D := M t - M s
  have hS : MemLp (M s) 2 P := hW.memLp_itoIntegral hc hH s
  have hD : MemLp D 2 P := (hW.memLp_itoIntegral hc hH t).sub hS
  have hD0 : P[D | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [MeasureTheory.condExp_sub (m := ℱ s) (hM.integrable t) (hM.integrable s),
      hM.condExp_ae_eq hst] with ω h1 h2
    rw [condExp_of_stronglyMeasurable (ℱ.le s) (hM.stronglyAdapted s) (hM.integrable s)] at h1
    dsimp [D] at h1 ⊢; linarith
  have hcross : P[M s * D | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ s) (hM.stronglyAdapted s)
      (hS.integrable_mul hD) ((hM.integrable t).sub (hM.integrable s)), hD0] with ω hp hz
    rw [hp, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]
  have hMt : P[fun ω ↦ M t ω ^ 2 | ℱ s] =ᵐ[P]
      P[(fun ω ↦ M s ω ^ 2) + (2 : ℝ) • (M s * D) + fun ω ↦ D ω ^ 2 | ℱ s] := by
    rw [show (fun ω ↦ M t ω ^ 2) = (fun ω ↦ M s ω ^ 2) + (2 : ℝ) • (M s * D) + fun ω ↦ D ω ^ 2 by
      ext ω; dsimp [D]; ring]
  filter_upwards [hMt, condExp_add (m := ℱ s)
      (hS.integrable_sq.add ((hS.integrable_mul hD).smul (2 : ℝ))) hD.integrable_sq,
    condExp_add (m := ℱ s) hS.integrable_sq ((hS.integrable_mul hD).smul (2 : ℝ)),
    condExp_smul (μ := P) (2 : ℝ) (M s * D) (ℱ s), hcross] with ω h0 h1 h2 h3 hcr
  rw [h0, h1, Pi.add_apply, h2, Pi.add_apply,
    show P[fun ω ↦ M s ω ^ 2 | ℱ s] = fun ω ↦ M s ω ^ 2 from
      condExp_of_stronglyMeasurable (ℱ.le s) ((hM.stronglyAdapted s).pow 2) hS.integrable_sq,
    h3, Pi.smul_apply, hcr, Pi.zero_apply, smul_zero, add_zero]; dsimp [M, D]; ring

/-- **Increment second-moment identity** for the Brownian Itô integral (`s ≤ t`). -/
theorem integral_sq_itoIntegral_sub (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (hW.itoIntegral H t ω - hW.itoIntegral H s ω) ^ 2 ∂P =
      ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) -
        ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure s).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  calc ∫ ω, (hW.itoIntegral H t ω - hW.itoIntegral H s ω) ^ 2 ∂P
      = ∫ ω, (P[fun ω' ↦ (hW.itoIntegral H t ω') ^ 2 | ℱ s] ω - (hW.itoIntegral H s ω) ^ 2) ∂P :=
        (integral_condExp (ℱ.le s)).symm.trans
          (integral_congr_ae (hW.condExp_sq_itoIntegral_sub hc hH hst))
    _ = (∫ ω, (hW.itoIntegral H t ω) ^ 2 ∂P) - ∫ ω, (hW.itoIntegral H s ω) ^ 2 ∂P := by
        rw [integral_sub integrable_condExp (hW.memLp_itoIntegral hc hH s).integrable_sq,
          integral_condExp (ℱ.le s)]
    _ = _ := by rw [hW.integral_sq_itoIntegral hc hH t, hW.integral_sq_itoIntegral hc hH s]

/-- **Deterministic horizon stopping of the Brownian Itô integral** at `S : ℝ≥0`. -/
theorem itoIntegral_indicator_Iic_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) (S : ℝ≥0) :
    hW.itoIntegral (fun t ω ↦ if t ≤ S then H t ω else 0) ≡ᵐ[P]
      fun t ω ↦ hW.itoIntegral H (min t S) ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hHS := hH.ite_le_const S
  have hcr : ∀ᵐ ω ∂P, Continuous (fun t ↦ hW.itoIntegral H (min t S) ω) := by
    filter_upwards [hW.ae_continuous_itoIntegral hc hH] with ω hω
    exact hω.comp (continuous_id.min continuous_const)
  rw [indist_iff_forall_ae_eq (hW.ae_continuous_itoIntegral hc hHS) hcr]; intro t
  obtain ⟨n, τ, a, hτ, ha, ha₂, herr⟩ := exists_seq_simpleHolding_memLp hH
  let τS (m j : ℕ) : ℝ≥0 := min (τ m j) S
  let aS (m j : ℕ) (ω : Ω) : ℝ := if τ m j ≤ S then a m j ω else 0
  have hτS (m : ℕ) : MonotoneOn (τS m) (Set.Iic (n m)) :=
    fun _ hi _ hj hij ↦ min_le_min_right S (hτ m hi hj hij)
  have haS (m j : ℕ) (hj : j < n m) : StronglyMeasurable[ℱ (τS m j)] (aS m j) :=
    (clippedHeight_props hj (ha m) (ha₂ m) S).1
  have haS₂ (m j : ℕ) (hj : j < n m) : MemLp (aS m j) 2 P :=
    (clippedHeight_props hj (ha m) (ha₂ m) S).2
  have hhold_eq (m : ℕ) {u : ℝ≥0} (hu0 : 0 < u) (ω : Ω) :
      simpleHolding (τS m) (n m) (aS m) u ω =
        if u ≤ S then simpleHolding (τ m) (n m) (a m) u ω else 0 := by
    rw [show simpleHolding (τS m) (n m) (aS m) u ω = simpleHolding (τS m) (n m) (a m) u ω by
      simp only [simpleHolding_def, τS, aS]; refine sum_congr rfl fun j hj ↦ ?_
      by_cases hjS : τ m j ≤ S
      · simp [hjS]
      · have hSj := le_of_not_ge hjS
        simp [hjS, min_eq_right hSj, min_eq_right
          (hSj.trans (hτ m (mem_range.mp hj).le (Nat.succ_le_of_lt (mem_range.mp hj))
            (Nat.le_succ j)))], simpleHolding_min_horizon S u ω]
    by_cases huS : u ≤ S <;> simp [Set.mem_Ioc, hu0, huS]
  have herrS : Tendsto (fun m ↦ eLpNorm
      (fun p ↦ simpleHolding (τS m) (n m) (aS m) p.1 p.2 -
        (if p.1 ≤ S then H p.1 p.2 else 0)) 2 ((timeMeasure t).prod P)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herr t)
      (fun _ ↦ zero_le) fun m ↦ by
      have hnull : ((timeMeasure t).prod P) ({0} ×ˢ (univ : Set Ω)) = 0 := by
        rw [Measure.prod_prod, timeMeasure_singleton_zero, zero_mul]
      refine eLpNorm_mono_ae (((brownianIntegrable_simpleHolding (haS m) (haS₂ m)).memLp_timeMeasure
          t).sub (hHS.memLp_timeMeasure t)).aestronglyMeasurable
        (Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull) fun p hp ↦ ?_)
      rw [hhold_eq m (pos_iff_ne_zero.mpr fun h0 ↦ hp ⟨h0, trivial⟩) p.2]
      by_cases hpS : p.1 ≤ S <;> simp [hpS]
  have hgains_eq (m : ℕ) : simpleGains (τS m) (n m) (aS m) W t =
      simpleGains (τ m) (n m) (a m) W (min t S) := funext fun ω ↦ by
    rw [← simpleGains_min_horizon S t W ω]
    exact simpleGains_congr_of_eq_on_Ioc (hτS m) (hτS m) W t ω fun u hu ↦ by
      rw [hhold_eq m hu.1 ω, simpleHolding_min_horizon S u ω]
      by_cases huS : u ≤ S <;> simp [Set.mem_Ioc, hu.1, huS]
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hW.memLp_simpleGains (hτS m) (haS m) (haS₂ m) t)
    (hW.memLp_itoIntegral hc hHS t) (hW.memLp_itoIntegral hc hH (min t S))
    ((hW.isBrownianItoIntegral_itoIntegral hc hHS).tendsto_simpleGains t n τS aS hτS haS haS₂ herrS)
    (by simp_rw [hgains_eq]
        exact (hW.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains (min t S)
          n τ a hτ ha ha₂ (herr (min t S)))

end ItoIntegral

end TauCeti.Probability.IsFilteredPreBrownianReal

end
end
