module

public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import Mathlib.Probability.Process.LocalProperty
public import TauCeti.MeasureTheory.Measure.NNReal

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoFormula.Brownian
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.BrownianMotion.Predictable
import TauCeti.Probability.Martingale.Local.Congruence
import TauCeti.Probability.Process.Patching
import TauCeti.Probability.Process.StochasticInterval

/-!
# Localized Brownian Itô Integration and the Brownian Self-Integral

This module constructs the localized continuous-time Brownian Itô integral on
`TauCeti.LocallyBrownianIntegrable ℱ P` over raw filtrations without right-continuity or
null-completion hypotheses, evaluates the quadratic Brownian self-integral, and provides
domain-authentic `[Nontrivial]` witnesses on Wiener and Gaussian spaces.

## Main declarations

* `IsFilteredPreBrownianReal`: `exists_localItoIntegral`, `localItoIntegral`,
  `localItoIntegral_def`, `isStronglyPredictable_localItoIntegral`,
  `ae_continuous_localItoIntegral`, `locally_martingale_localItoIntegral`,
  `stoppedProcess_localItoIntegral_eq_itoIntegral_indist`,
  `localItoIntegral_eq_itoIntegral_indist`, `stoppedProcess_localItoIntegral_indist`,
  `localItoIntegral_const_indist`, `localItoIntegral_add_indist`,
  `localItoIntegral_const_mul_indist`, `localItoIntegral_sub_indist`,
  `localItoIntegral_congr_indist`, `brownianIntegrable_self`, `itoIntegral_self_indist`,
  `localItoIntegral_self_indist`, `exists_indist_brownianIntegrable_itoIntegral_self_indist`.
* `ProbabilityTheory`: `exists_locallyBrownianIntegrable_localItoIntegral_self`,
  `exists_isStronglyPredictable_not_locallyBrownianIntegrable`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### Localized Brownian Itô integral on `LocallyBrownianIntegrable` -/

section LocalItoIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W H G : ℝ≥0 → Ω → ℝ}

private lemma ite_le_inf [DecidableRel ((· ≤ ·) : WithTop ℝ≥0 → WithTop ℝ≥0 → Prop)]
    (H : ℝ≥0 → Ω → ℝ) (σ τ : Ω → WithTop ℝ≥0) :
    (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (σ ⊓ τ) ω then H t ω else 0) =
      fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        (if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0) else 0 := by
  ext t ω; change (if (t : WithTop ℝ≥0) ≤ σ ω ⊓ τ ω then H t ω else 0) = _
  by_cases h1 : (t : WithTop ℝ≥0) ≤ σ ω <;> by_cases h2 : (t : WithTop ℝ≥0) ≤ τ ω
  · rw [ite_eq_left (le_inf h1 h2), ite_eq_left h2, ite_eq_left h1]
  · rw [ite_eq_right (fun h ↦ h2 (h.trans inf_le_right)), ite_eq_right h2]
  · rw [ite_eq_right (fun h ↦ h1 (h.trans inf_le_left)), ite_eq_left h2, ite_eq_right h1]
  · rw [ite_eq_right (fun h ↦ h2 (h.trans inf_le_right)), ite_eq_right h2]

/-- **Existence of the localized Brownian Itô integral** on `LocallyBrownianIntegrable ℱ P`:
every `H ∈ LocallyBrownianIntegrable ℱ P` admits a strongly predictable, `P`-a.s. continuous
`(ℱ, P)`-local martingale `I` and an `(ℱ, P)`-localizing sequence `τ` such that each truncated
integrand `H · 1_{⟦0, τ n⟧}` lies in `BrownianIntegrable ℱ P` and `stoppedProcess I (τ n)` is
`P`-indistinguishable from `hW.itoIntegral (H · 1_{⟦0, τ n⟧})`. -/
theorem exists_localItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) :
    ∃ I : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ I ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ I t ω)) ∧
      Locally (fun Y ↦ Martingale Y ℱ P) ℱ I P ∧
      ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence ℱ τ P ∧ (∀ n, BrownianIntegrable ℱ P
          (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then H t ω else 0)) ∧
        ∀ n, stoppedProcess I (τ n) ≡ᵐ[P]
          hW.itoIntegral (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then H t ω else 0) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨τ, hτ_loc, hτ_mono, hτ_pos, hτ_bi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  let Hτ (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := if (t : WithTop ℝ≥0) ≤ τ n ω then H t ω else 0
  let I : ℝ≥0 → Ω → ℝ := fun t ω ↦ limUnder atTop (fun n ↦ hW.itoIntegral (Hτ n) t ω)
  have hI_pred : IsStronglyPredictable ℱ I := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact StronglyMeasurable.limUnder fun n ↦ hW.isStronglyPredictable_itoIntegral hc (hτ_bi n)
  have hcompat (n m : ℕ) (hnm : n ≤ m) :
      stoppedProcess (hW.itoIntegral (Hτ m)) (τ n) ≡ᵐ[P] hW.itoIntegral (Hτ n) :=
    (hW.stoppedProcess_itoIntegral_indist hc (hτ_bi m) (hτ_loc.isStoppingTime n)).trans <|
      hW.itoIntegral_congr_indist hc ((hτ_bi m).ite_le (hτ_loc.isStoppingTime n))
        (hτ_bi n).isStronglyPredictable fun _ ↦ .of_forall fun ⟨s, ω⟩ ↦ by
          change (if (s : WithTop ℝ≥0) ≤ τ n ω then Hτ m s ω else 0) = Hτ n s ω
          dsimp only [Hτ]; by_cases hsn : (s : WithTop ℝ≥0) ≤ τ n ω
          · rw [ite_eq_left hsn, ite_eq_left hsn, ite_eq_left (hsn.trans (hτ_mono hnm ω))]
          · rw [ite_eq_right hsn, ite_eq_right hsn]
  obtain ⟨X, -, hX_cont, hX_stop⟩ := exists_isStronglyProgressive_patch_stoppedProcess
    hτ_loc.tendsto_top
    (fun n ↦ (hW.isStronglyPredictable_itoIntegral hc (hτ_bi n)).isStronglyProgressive)
    (fun n ↦ hW.ae_continuous_itoIntegral hc (hτ_bi n)) hcompat
  have hIX : I ≡ᵐ[P] X := indist_of_ae_eq_before_lifetimes hτ_loc.tendsto_top fun n ↦
    (ae_all_iff.mpr hX_stop).mono fun ω hω t ht ↦ (tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨n, fun m hm ↦ by
        simpa only [stoppedProcess_eq_of_le (ht.trans (hτ_mono hm ω))] using hω m t⟩)).limUnder_eq
  have hI_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ I t ω) := by
    filter_upwards [hX_cont, hIX] with _ hcX hω; exact hcX.congr fun t ↦ (hω t).symm
  have hstop_cut (n : ℕ) : stoppedProcess I (τ n) ≡ᵐ[P] hW.itoIntegral (Hτ n) :=
    Indistinguishable.trans (Y := stoppedProcess X (τ n))
      (hIX.mono fun _ hω _ ↦ hω _) (hX_stop n)
  have hloc_mart : Locally (fun Y ↦ Martingale Y ℱ P) ℱ I P :=
    hI_pred.isStronglyProgressive.locally_martingale_of_ae_stopped_eq
      hτ_loc (fun n ↦ hW.martingale_itoIntegral hc (hτ_bi n)) fun n t ↦
        (hstop_cut n).mono fun ω hω ↦ by
          rw [stoppedProcess_indicator_comm']
          change hW.itoIntegral (Hτ n) t ω =
            {ω' | (⊥ : WithTop ℝ≥0) < τ n ω'}.indicator (stoppedProcess I (τ n) t) ω
          rw [indicator_of_mem (hτ_pos n ω)]; exact (hω t).symm
  exact ⟨I, hI_pred, hI_cont, hloc_mart, τ, hτ_loc, hτ_bi, hstop_cut⟩

/-- The **localized Brownian Itô integral** on `LocallyBrownianIntegrable ℱ P`, defaulting to
`0` outside the domain where `W` has a.s. continuous paths and `LocallyBrownianIntegrable ℱ P H`
holds. -/
def localItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P) (H : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := by
  classical
  exact if h : (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧ LocallyBrownianIntegrable ℱ P H then
    (hW.exists_localItoIntegral h.1 h.2).choose else 0

/-- Definitional unfolding lemma for `IsFilteredPreBrownianReal.localItoIntegral`. -/
theorem localItoIntegral_def (hW : IsFilteredPreBrownianReal ℱ W P) (H : ℝ≥0 → Ω → ℝ) :
    hW.localItoIntegral H = by
      classical
      exact if h : (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧ LocallyBrownianIntegrable ℱ P H then
        (hW.exists_localItoIntegral h.1 h.2).choose else 0 := by rfl

private lemma localItoIntegral_eq_choose (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) :
    hW.localItoIntegral H = (hW.exists_localItoIntegral hc hH).choose := by
  classical rw [localItoIntegral_def]; exact dite_eq_left ⟨hc, hH⟩

/-- `localItoIntegral` is strongly predictable on any raw filtration `ℱ`. -/
theorem isStronglyPredictable_localItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (H : ℝ≥0 → Ω → ℝ) : IsStronglyPredictable ℱ (hW.localItoIntegral H) := by
  classical rw [localItoIntegral_def]; split_ifs with h
  · exact (hW.exists_localItoIntegral h.1 h.2).choose_spec.1
  · exact stronglyMeasurable_const

/-- Sample paths of `localItoIntegral` are `P`-almost surely continuous on
`LocallyBrownianIntegrable ℱ P`. -/
theorem ae_continuous_localItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ hW.localItoIntegral H t ω) := by
  rw [hW.localItoIntegral_eq_choose hc hH]; exact (hW.exists_localItoIntegral hc hH).choose_spec.2.1

/-- `localItoIntegral` is a native `(ℱ, P)`-local martingale on any raw filtration `ℱ`. -/
theorem locally_martingale_localItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ (hW.localItoIntegral H) P := by
  rw [hW.localItoIntegral_eq_choose hc hH]
  exact (hW.exists_localItoIntegral hc hH).choose_spec.2.2.1

private lemma exists_localizingSequence_localItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence ℱ τ P ∧ (∀ n, BrownianIntegrable ℱ P
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then H t ω else 0)) ∧
      ∀ n, stoppedProcess (hW.localItoIntegral H) (τ n) ≡ᵐ[P]
        hW.itoIntegral (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then H t ω else 0) := by
  rw [hW.localItoIntegral_eq_choose hc hH]
  exact (hW.exists_localItoIntegral hc hH).choose_spec.2.2.2

/-- Whenever stopping `H ∈ LocallyBrownianIntegrable ℱ P` at an `ℱ`-stopping time `σ` lands in
`BrownianIntegrable ℱ P`, `stoppedProcess (hW.localItoIntegral H) σ` agrees with
`hW.itoIntegral` of the stopped integrand up to `P`-indistinguishability. -/
theorem stoppedProcess_localItoIntegral_eq_itoIntegral_indist
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ)
    (hHσ : BrownianIntegrable ℱ P (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0)) :
    stoppedProcess (hW.localItoIntegral H) σ ≡ᵐ[P]
      hW.itoIntegral (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0) := by
  classical
  obtain ⟨τ, hτ_loc, hτ_bi, hτ_stop⟩ := hW.exists_localizingSequence_localItoIntegral hc hH
  refine indist_of_ae_eq_before_lifetimes hτ_loc.tendsto_top fun n ↦ ?_
  have hcomm : stoppedProcess (stoppedProcess (hW.localItoIntegral H) σ) (τ n) ≡ᵐ[P]
      stoppedProcess (hW.itoIntegral (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0))
        (τ n) := by
    rw [stoppedProcess_stoppedProcess, inf_comm, ← stoppedProcess_stoppedProcess]
    refine Indistinguishable.trans
      (Y := stoppedProcess (hW.itoIntegral fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then H t ω else 0)
        σ) ((hτ_stop n).mono fun _ hω _ ↦ hω _)
      ((hW.stoppedProcess_itoIntegral_indist hc (hτ_bi n) hσ).trans ?_)
    rw [← ite_le_inf H (τ n) σ, inf_comm, ite_le_inf H σ (τ n)]
    exact hW.itoIntegral_ite_le_indist hc hHσ (hτ_loc.isStoppingTime n)
  exact hcomm.mono fun _ hω t ht ↦ by simpa only [stoppedProcess_eq_of_le ht] using hω t

/-- For `H ∈ BrownianIntegrable ℱ P`, `localItoIntegral H` is `P`-indistinguishable from
`itoIntegral H`. -/
theorem localItoIntegral_eq_itoIntegral_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) :
    hW.localItoIntegral H ≡ᵐ[P] hW.itoIntegral H := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have htop_fn : (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0) then H t ω else 0) =
      H := by ext t ω; exact ite_eq_left le_top
  have h := hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH.locallyBrownianIntegrable
    ((isLocalizingSequence_const_top ℱ P).isStoppingTime 0) (by rw [htop_fn]; exact hH)
  rwa [stoppedProcess_const_top, htop_fn] at h

/-- **Stopping-time consistency of `localItoIntegral`**: stopping `hW.localItoIntegral H` at any
`ℱ`-stopping time `τ` is `P`-indistinguishable from `hW.localItoIntegral` of `H · 1_{⟦0, τ⟧}`. -/
theorem stoppedProcess_localItoIntegral_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    stoppedProcess (hW.localItoIntegral H) τ ≡ᵐ[P]
      hW.localItoIntegral (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0) := by
  classical
  obtain ⟨σ, hσ_loc, hσ_bi, hσ_stop⟩ := hW.exists_localizingSequence_localItoIntegral hc hH
  refine indist_of_ae_eq_before_lifetimes hσ_loc.tendsto_top fun n ↦ ?_
  let Hτ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0
  have heq_fn : (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then Hτ t ω else 0) =
      fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        (if (t : WithTop ℝ≥0) ≤ σ n ω then H t ω else 0) else 0 := by
    rw [← ite_le_inf H τ (σ n), inf_comm, ite_le_inf H (σ n) τ]
  have hcomm : stoppedProcess (stoppedProcess (hW.localItoIntegral H) τ) (σ n) ≡ᵐ[P]
      stoppedProcess (hW.localItoIntegral Hτ) (σ n) := by
    rw [stoppedProcess_stoppedProcess, inf_comm, ← stoppedProcess_stoppedProcess]
    refine Indistinguishable.trans
      (Y := stoppedProcess (hW.itoIntegral fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then H t ω else 0)
        τ) ((hσ_stop n).mono fun _ hω _ ↦ hω _)
      ((hW.stoppedProcess_itoIntegral_indist hc (hσ_bi n) hτ).trans ?_)
    rw [← heq_fn]; exact (hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc (hH.ite_le hτ)
      (hσ_loc.isStoppingTime n) (by rw [heq_fn]; exact (hσ_bi n).ite_le hτ)).symm
  exact hcomm.mono fun _ hω t ht ↦ by simpa only [stoppedProcess_eq_of_le ht] using hω t

/-- Symmetric form of `stoppedProcess_localItoIntegral_indist`. -/
theorem localItoIntegral_ite_le_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    hW.localItoIntegral (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0) ≡ᵐ[P]
      stoppedProcess (hW.localItoIntegral H) τ :=
  (hW.stoppedProcess_localItoIntegral_indist hc hH hτ).symm

/-- `localItoIntegral` vanishes `P`-almost surely at time `0`. -/
theorem localItoIntegral_zero_time_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) :
    hW.localItoIntegral H 0 =ᵐ[P] 0 := by
  obtain ⟨τ, -, hτ_bi, hτ_stop⟩ := hW.exists_localizingSequence_localItoIntegral hc hH
  filter_upwards [(hτ_stop 0).ae_eq_eval 0, hW.itoIntegral_zero_ae_eq hc (hτ_bi 0)] with ω hs h0
  exact (stoppedProcess_eq_of_le (bot_le : (0 : WithTop ℝ≥0) ≤ τ 0 ω)).symm.trans (hs.trans h0)

/-- `localItoIntegral 0` is `P`-indistinguishable from `0`. -/
theorem localItoIntegral_zero_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) : hW.localItoIntegral 0 ≡ᵐ[P] 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (hW.localItoIntegral_eq_itoIntegral_indist hc
    ((brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩)).trans
    (hW.itoIntegral_zero_indist hc)

/-- `localItoIntegral 1` is `P`-indistinguishable from `W`. -/
theorem localItoIntegral_one_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) : hW.localItoIntegral 1 ≡ᵐ[P] W := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (hW.localItoIntegral_eq_itoIntegral_indist hc
    ((brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩)).trans
    (hW.itoIntegral_one_indist hc)

private lemma localItoIntegral_eq_itoIntegral_on_ae_event
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) (hG : BrownianIntegrable ℱ P G) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (∀ᵐ s ∂(nnvolume.restrict (Ioc 0 t)), H s ω = G s ω) →
      hW.localItoIntegral H t ω = hW.itoIntegral G t ω := by
  classical
  obtain ⟨τ, hτ_loc, hτ_bi, hτ_stop⟩ := hW.exists_localizingSequence_localItoIntegral hc hH
  filter_upwards [hτ_loc.tendsto_top, ae_all_iff.mpr fun n ↦ (hτ_stop n).ae_eq_eval t,
    ae_all_iff.mpr fun n ↦ hW.itoIntegral_eq_zero_on_ae_event hc ((hτ_bi n).sub hG) t,
    ae_all_iff.mpr fun n ↦ (hW.itoIntegral_sub_indist hc (hτ_bi n) hG).ae_eq_eval t]
    with _ htop hs hz hsub hHG
  obtain ⟨n, hn⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  have hstop_eq := hs n; rw [stoppedProcess_eq_of_le hn.le] at hstop_eq; rw [hstop_eq]
  have h0 := hz n (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hHG] with s hs_mem heq
    dsimp only [Pi.sub_apply]
    rw [ite_eq_left ((WithTop.coe_le_coe.mpr hs_mem.2).trans hn.le), heq, sub_self])
  have hsub_n := hsub n; dsimp only [Pi.sub_apply] at hsub_n; linarith

/-- **Pathwise local evaluation of `localItoIntegral`**: outside one `P`-null set, on any path
`ω` where `H · ω = G · ω` on `Ioc 0 t` for `G ∈ BrownianIntegrable ℱ P`,
`hW.localItoIntegral H t ω = hW.itoIntegral G t ω`. -/
theorem localItoIntegral_eq_itoIntegral_on_event_ae (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    (hG : BrownianIntegrable ℱ P G) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (∀ s ∈ Ioc 0 t, H s ω = G s ω) → hW.localItoIntegral H t ω = hW.itoIntegral G t ω :=
  (localItoIntegral_eq_itoIntegral_on_ae_event hW hc hH hG t).mono fun _ hω heq ↦
    hω ((ae_restrict_mem measurableSet_Ioc).mono heq)

/-- **Pathwise locality of `localItoIntegral`**: outside one `P`-null set, `hW.localItoIntegral H`
vanishes at time `t` on every path `ω` along which `H · ω = 0` on `Ioc 0 t`. -/
theorem localItoIntegral_eq_zero_on_event_ae (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (∀ s ∈ Ioc 0 t, H s ω = 0) → hW.localItoIntegral H t ω = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h0_bi : BrownianIntegrable ℱ P 0 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  filter_upwards [hW.localItoIntegral_eq_itoIntegral_on_event_ae hc hH h0_bi t,
    (hW.itoIntegral_zero_indist hc).ae_eq_eval t] with _ hev hz hzero
  exact (hev hzero).trans hz

/-- For any `ℱ 0`-measurable random variable `ξ : Ω → ℝ` (with no integrability or moment
hypothesis), `localItoIntegral (fun _ ω ↦ ξ ω)` is `P`-indistinguishable from
`fun t ω ↦ ξ ω * (W t ω - W 0 ω)`. -/
theorem localItoIntegral_const_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ 0] ξ) :
    hW.localItoIntegral (fun _ ω ↦ ξ ω) ≡ᵐ[P] fun t ω ↦ ξ ω * (W t ω - W 0 ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hH := (locallyBrownianIntegrable_const_iff (P := P)).mpr hξ
  have hcr : ∀ᵐ ω ∂P, Continuous (fun t ↦ ξ ω * (W t ω - W 0 ω)) :=
    hc.mono fun _ hω ↦ continuous_const.mul (hω.sub continuous_const)
  rw [indist_iff_forall_ae_eq (hW.ae_continuous_localItoIntegral hc hH) hcr]; intro t
  let ξn (n : ℕ) (ω : Ω) : ℝ := {ω' | |ξ ω'| ≤ (n : ℝ)}.indicator ξ ω
  have hsm (n : ℕ) : StronglyMeasurable[ℱ 0] (ξn n) :=
    hξ.indicator (measurableSet_le hξ.norm.measurable measurable_const)
  have hlp (n : ℕ) : MemLp (ξn n) 2 P :=
    MemLp.of_bound ((hsm n).mono (ℱ.le 0)).aestronglyMeasurable n (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp only [ξn]; by_cases h : |ξ ω| ≤ (n : ℝ) <;>
        [rwa [indicator_of_mem h]; (rw [indicator_of_notMem h, abs_zero]; positivity)])
  have hbi (n : ℕ) : BrownianIntegrable ℱ P (fun _ ω ↦ ξn n ω) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨hsm n, hlp n⟩
  filter_upwards [ae_all_iff.mpr fun n ↦
      hW.localItoIntegral_eq_itoIntegral_on_event_ae hc hH (hbi n) t,
    ae_all_iff.mpr fun n ↦ (hW.itoIntegral_const_indist hc (hsm n) (hlp n)).ae_eq_eval t]
    with ω hev hc_n
  obtain ⟨n, hn⟩ := exists_nat_ge |ξ ω|
  have hξ_eq : ξn n ω = ξ ω := indicator_of_mem hn _
  exact (hev n fun _ _ ↦ hξ_eq.symm).trans ((hc_n n).trans (by rw [hξ_eq]))

/-- **Additivity of `localItoIntegral`** up to `P`-indistinguishability. -/
theorem localItoIntegral_add_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    (hG : LocallyBrownianIntegrable ℱ P G) :
    hW.localItoIntegral (H + G) ≡ᵐ[P] hW.localItoIntegral H + hW.localItoIntegral G := by
  classical
  obtain ⟨τH, hτH_loc, hτH_bi, _⟩ := hW.exists_localizingSequence_localItoIntegral hc hH
  obtain ⟨τG, hτG_loc, hτG_bi, _⟩ := hW.exists_localizingSequence_localItoIntegral hc hG
  refine indist_of_ae_eq_before_lifetimes (hτH_loc.min hτG_loc).tendsto_top fun n ↦ ?_
  let σ : Ω → WithTop ℝ≥0 := τH n ⊓ τG n
  have hσn : IsStoppingTime ℱ σ := (hτH_loc.isStoppingTime n).min (hτG_loc.isStoppingTime n)
  have hH_n := ite_le_inf H (τH n) (τG n) ▸ (hτH_bi n).ite_le (hτG_loc.isStoppingTime n)
  have hG_n : BrownianIntegrable ℱ P
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then G t ω else 0) := by
    change BrownianIntegrable ℱ P (fun (t : ℝ≥0) ω ↦
      if (t : WithTop ℝ≥0) ≤ (τH n ⊓ τG n) ω then G t ω else 0)
    rw [inf_comm, ite_le_inf G (τG n) (τH n)]
    exact (hτG_bi n).ite_le (hτH_loc.isStoppingTime n)
  have hsum_fn : (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then H t ω + G t ω else 0) =
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0) +
        (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then G t ω else 0) := by
    ext t ω; by_cases h : (t : WithTop ℝ≥0) ≤ σ ω <;>
      [rw [ite_eq_left h, Pi.add_apply, Pi.add_apply, ite_eq_left h, ite_eq_left h];
       rw [ite_eq_right h, Pi.add_apply, Pi.add_apply, ite_eq_right h, ite_eq_right h, add_zero]]
  have hSG := hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc (hH.add hG)
    hσn (by rw [hsum_fn]; exact hH_n.add hG_n)
  rw [hsum_fn] at hSG
  filter_upwards [hSG, hW.itoIntegral_add_indist hc hH_n hG_n,
    hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH hσn hH_n,
    hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hG hσn hG_n]
    with ω h1 h2 h3 h4 t ht
  have ht' : (t : WithTop ℝ≥0) ≤ σ ω := ht
  have hs1 := h1 t; have hs2 := h2 t; have hs3 := h3 t; have hs4 := h4 t
  rw [stoppedProcess_eq_of_le ht'] at hs1 hs3 hs4
  exact hs1.trans (hs2.trans (by dsimp only [Pi.add_apply] at hs2 ⊢; rw [← hs3, ← hs4]))

/-- **Scalar homogeneity of `localItoIntegral`** up to `P`-indistinguishability. -/
theorem localItoIntegral_const_mul_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (c : ℝ) (hH : LocallyBrownianIntegrable ℱ P H) :
    hW.localItoIntegral (fun t ω ↦ c * H t ω) ≡ᵐ[P] fun t ω ↦ c * hW.localItoIntegral H t ω := by
  classical
  obtain ⟨τ, hτ_loc, hτ_bi, hτ_stop⟩ := hW.exists_localizingSequence_localItoIntegral hc hH
  refine indist_of_ae_eq_before_lifetimes hτ_loc.tendsto_top fun n ↦ ?_
  have hcmul_fn : (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then c * H t ω else 0) =
      fun (t : ℝ≥0) ω ↦ c * (if (t : WithTop ℝ≥0) ≤ τ n ω then H t ω else 0) := by
    ext t ω; by_cases h : (t : WithTop ℝ≥0) ≤ τ n ω <;>
      [rw [ite_eq_left h, ite_eq_left h]; rw [ite_eq_right h, ite_eq_right h, mul_zero]]
  have hc_stop := hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc (hH.const_mul c)
    (hτ_loc.isStoppingTime n) (by rw [hcmul_fn]; exact (hτ_bi n).const_mul c)
  rw [hcmul_fn] at hc_stop
  filter_upwards [hc_stop, hW.itoIntegral_const_mul_indist hc (hτ_bi n) c, hτ_stop n]
    with _ h1 h2 h3 t ht
  have hs1 := h1 t; have hs2 := h2 t; have hs3 := h3 t
  rw [stoppedProcess_eq_of_le ht] at hs1 hs3; rw [hs1, hs2, hs3]

/-- **Negation of `localItoIntegral`** up to `P`-indistinguishability. -/
theorem localItoIntegral_neg_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) :
    hW.localItoIntegral (-H) ≡ᵐ[P] -hW.localItoIntegral H := by
  rw [show (-H : ℝ≥0 → Ω → ℝ) = fun t ω ↦ (-1 : ℝ) * H t ω by ext t ω; simp]
  exact (hW.localItoIntegral_const_mul_indist hc (-1) hH).mono fun _ hω t ↦ by simpa using hω t

/-- **Subtraction linearity of `localItoIntegral`** up to `P`-indistinguishability. -/
theorem localItoIntegral_sub_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    (hG : LocallyBrownianIntegrable ℱ P G) :
    hW.localItoIntegral (H - G) ≡ᵐ[P] hW.localItoIntegral H - hW.localItoIntegral G := by
  rw [sub_eq_add_neg]; refine (hW.localItoIntegral_add_indist hc hH hG.neg).trans ?_
  filter_upwards [hW.localItoIntegral_neg_indist hc hG] with _ hneg t
  simp only [Pi.add_apply, Pi.sub_apply, hneg t, Pi.neg_apply, ← sub_eq_add_neg]

/-- **Almost-everywhere congruence of `localItoIntegral`**: if `G` is strongly predictable and
for every `T : ℝ≥0` one has `H · ω =ᵐ[nnvolume.restrict (Ioc 0 T)] G · ω` for `P`-a.e. `ω`, then
`hW.localItoIntegral H` and `hW.localItoIntegral G` are `P`-indistinguishable. -/
theorem localItoIntegral_congr_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    (hG_pred : IsStronglyPredictable ℱ G)
    (heq : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 T)), H s ω = G s ω) :
    hW.localItoIntegral H ≡ᵐ[P] hW.localItoIntegral G := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hG : LocallyBrownianIntegrable ℱ P G :=
    locallyBrownianIntegrable_iff_nat.mpr ⟨hG_pred, fun n ↦ by
      filter_upwards [hH.ae_memLp, heq n] with _ hω heq_ω
      have hm := hω n; rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] at hm
      rw [← NNReal.coe_natCast n, NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
      exact hm.ae_eq heq_ω⟩
  rw [indist_iff_forall_ae_eq (hW.ae_continuous_localItoIntegral hc hH)
    (hW.ae_continuous_localItoIntegral hc hG)]; intro t
  have h0_bi : BrownianIntegrable ℱ P 0 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  filter_upwards [(hW.localItoIntegral_sub_indist hc hH hG).ae_eq_eval t,
    localItoIntegral_eq_itoIntegral_on_ae_event hW hc (hH.sub hG) h0_bi t,
    (hW.itoIntegral_zero_indist hc).ae_eq_eval t, heq t] with _ hsub hev hz heq_t
  have hdiff0 : hW.localItoIntegral (H - G) t _ = 0 :=
    (hev (heq_t.mono fun _ hs ↦ by simp [hs])).trans hz
  dsimp only [Pi.sub_apply] at hsub; linarith

end LocalItoIntegral

/-! ### The Brownian quadratic self-integral -/

section BrownianSelfIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- Any strongly predictable filtered pre-Brownian motion belongs to `BrownianIntegrable ℱ P`. -/
theorem brownianIntegrable_self (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWp : IsStronglyPredictable ℱ W) : BrownianIntegrable ℱ P W := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨hWp, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have haesm := (hWp.mono ℱ.predictable_le_prod).aestronglyMeasurable
    (μ := (nnvolume.restrict (Ioc 0 T)).prod P)
  refine (memLp_two_iff_integrable_sq haesm).mpr ⟨haesm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _),
    lintegral_prod _ (haesm.aemeasurable.pow_const 2).ennreal_ofReal]
  refine (setLIntegral_mono (g := fun _ ↦ (T : ℝ≥0∞)) measurable_const fun s hs ↦ ?_).trans_lt
    (by rw [setLIntegral_const, nnvolume_Ioc, tsub_zero]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)
  change (∫⁻ ω, ENNReal.ofReal (W s ω ^ 2) ∂P) ≤ (T : ℝ≥0∞)
  rw [← ofReal_integral_eq_lintegral_ofReal (hW.memLp_eval s (by simp)).integrable_sq
    (.of_forall fun _ ↦ sq_nonneg _)]
  have hsub := hW.integral_sq_sub_of_le (zero_le : (0 : ℝ≥0) ≤ s)
  rw [NNReal.coe_zero, sub_zero] at hsub
  rw [(integral_congr_ae (hW.eval_zero_ae_eq_zero.mono fun _ h0 ↦ by simp [h0])).trans hsub,
    ENNReal.ofReal_coe_nnreal]
  exact ENNReal.coe_le_coe.mpr hs.2

/-- **Brownian quadratic Itô self-integral**: for a strongly predictable filtered Brownian
motion `W`, `hW.itoIntegral W` is `P`-indistinguishable from `fun t ω ↦ (W t ω ^ 2 - t) / 2`. -/
theorem itoIntegral_self_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W) :
    hW.itoIntegral W ≡ᵐ[P] fun t ω ↦ (W t ω ^ 2 - (t : ℝ)) / 2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hWb := hW.brownianIntegrable_self hWp
  have hcr : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ (W t ω ^ 2 - (t : ℝ)) / 2) :=
    hc.mono fun _ hω ↦ ((hω.pow 2).sub NNReal.continuous_coe).div_const 2
  rw [indist_iff_forall_ae_eq (hW.ae_continuous_itoIntegral hc hWb) hcr]; intro t
  let n (m : ℕ) : ℕ := 2 ^ m; let τ (m j : ℕ) : ℝ≥0 := (j : ℝ≥0) * t / (2 : ℝ≥0) ^ m
  let a (m j : ℕ) (ω : Ω) : ℝ := W (τ m j) ω
  have hτ_mono (m : ℕ) : Monotone (τ m) := fun _ _ hij ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le)
      (by positivity)
  have hτ (m : ℕ) : MonotoneOn (τ m) (Iic (n m)) := (hτ_mono m).monotoneOn _
  have ha (m j : ℕ) : StronglyMeasurable[ℱ (τ m j)] (a m j) :=
    (hW.adapted (τ m j)).stronglyMeasurable
  have ha₂ (m j : ℕ) : MemLp (a m j) 2 P := hW.memLp_eval (τ m j) (by simp)
  have hτ_zero (m : ℕ) : τ m 0 = 0 := by simp [τ]
  have hτ_last (m : ℕ) : τ m (n m) = t := by
    dsimp [τ, n]; rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]
  have hτ_step (m j : ℕ) : (τ m (j + 1) : ℝ) - τ m j = (t : ℝ) * (1 / 2 : ℝ) ^ m := by
    dsimp [τ]; push_cast; rw [one_div_pow]; ring
  have herr : Tendsto (fun m ↦ eLpNorm
      (fun p ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - W p.1 p.2) 2
        ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    have hm_diff (m : ℕ) : MemLp
        (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - W p.1 p.2) 2
        ((timeMeasure t).prod P) := by
      simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def, Pi.sub_def,
        Function.uncurry_def] using
        ((brownianIntegrable_simpleHolding (fun j _ ↦ ha m j)
          (fun j _ ↦ ha₂ m j)).sub hWb).memLp t
    refine tendsto_eLpNorm_two_zero_of_tendsto_integral_sq hm_diff ?_
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul ((t : ℝ) ^ 2))
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal (hm_diff m).integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _),
      lintegral_prod _ ((hm_diff m).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal,
      timeMeasure_def, ← nnvolume_def]
    refine (setLIntegral_mono (g := fun _ ↦ ENNReal.ofReal ((t : ℝ) * (1 / 2 : ℝ) ^ m))
      measurable_const fun s hs ↦ ?_).trans_eq ?_
    · obtain ⟨j, hj, hsj⟩ := exists_lt_mem_Ioc_of_mem_Ioc
        (by rwa [hτ_zero, hτ_last] : s ∈ Ioc (τ m 0) (τ m (n m)))
      simp_rw [show ∀ ω, (simpleHolding (τ m) (n m) (a m) s ω - W s ω) ^ 2 =
        (W s ω - W (τ m j) ω) ^ 2 from fun ω ↦ by
        rw [simpleHolding_of_mem_Ioc (hτ m) hj hsj]; dsimp [a]; ring]
      have hsub_lp : MemLp (fun ω ↦ W s ω - W (τ m j) ω) 2 P :=
        (hW.memLp_eval s (by simp)).sub (hW.memLp_eval (τ m j) (by simp))
      rw [← ofReal_integral_eq_lintegral_ofReal hsub_lp.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _), hW.integral_sq_sub_of_le hsj.1.le]
      exact ENNReal.ofReal_le_ofReal (by linarith [NNReal.coe_le_coe.mpr hsj.2, hτ_step m j])
    · rw [setLIntegral_const, nnvolume_Ioc, tsub_zero, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [one_div_pow]; ring
  let grid (m : ℕ) (i : Fin (2 ^ m + 1)) : ℝ≥0 := τ m i
  have hgains_eq (m : ℕ) (ω : Ω) :
      simpleGains (τ m) (n m) (a m) W t ω = leftItoSum (W · ω) (W · ω) (grid m) := by
    rw [simpleGains_def, leftItoSum_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi1 : τ m (i.val + 1) ≤ t := hτ_last m ▸ hτ_mono m (Nat.succ_le_of_lt i.isLt)
    simp [grid, a, min_eq_left hi1, min_eq_left ((hτ_mono m (Nat.le_succ _)).trans hi1),
      Fin.val_succ, Fin.val_castSucc]
  have hm_target : MemLp (fun ω ↦ (W t ω ^ 2 - (t : ℝ)) / 2) 2 P := by
    simpa only [div_eq_inv_mul] using
      (hW.memLp_sq_sub_time t (p := 2) (by simp)).const_mul (2 : ℝ)⁻¹
  have ht2 : Tendsto (fun m ↦ eLpNorm
      (simpleGains (τ m) (n m) (a m) W t - fun ω ↦ (W t ω ^ 2 - (t : ℝ)) / 2) 2 P)
      atTop (𝓝 0) :=
    tendsto_eLpNorm_two_zero_of_tendsto_integral_sq
      (fun m ↦ (hW.memLp_simpleGains (hτ m) (fun j _ ↦ ha m j)
        (fun j _ ↦ ha₂ m j) t).sub hm_target) <|
      (hW.toIsPreBrownianReal.tendsto_integral_sq_leftItoSum_self_sub
        (grid := grid) (T := t) (fun m _ _ hij ↦ hτ_mono m hij) hτ_zero hτ_last
        (δ := fun m ↦ (t : ℝ) * (1 / 2 : ℝ) ^ m) (fun m i ↦ (hτ_step m i.val).le)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul (t : ℝ))).congr fun m ↦
        integral_congr_ae (hW.eval_zero_ae_eq_zero.mono fun ω h0 ↦ by simp [hgains_eq m ω, h0])
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hW.memLp_simpleGains (hτ m) (fun j _ ↦ ha m j) (fun j _ ↦ ha₂ m j) t)
    (hW.memLp_itoIntegral hc hWb t) hm_target
    ((hW.isBrownianItoIntegral_itoIntegral hc hWb).tendsto_simpleGains t
      n τ a hτ (fun m j _ ↦ ha m j) (fun m j _ ↦ ha₂ m j) herr) ht2

/-- **Localized Brownian self-integral**: for a strongly predictable filtered Brownian motion
`W`, `hW.localItoIntegral W` is `P`-indistinguishable from `fun t ω ↦ (W t ω ^ 2 - t) / 2`. -/
theorem localItoIntegral_self_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W) :
    hW.localItoIntegral W ≡ᵐ[P] fun t ω ↦ (W t ω ^ 2 - (t : ℝ)) / 2 :=
  (hW.localItoIntegral_eq_itoIntegral_indist hc (hW.brownianIntegrable_self hWp)).trans
    (hW.itoIntegral_self_indist hc hWp)

/-- Any filtered Brownian motion `W` on a raw filtration `ℱ` (with `P`-a.s. continuous paths,
without assuming literal predictability of `W`) admits a `P`-indistinguishable modification `W'
∈ BrownianIntegrable ℱ P` whose Brownian Itô integral against `W` is `P`-indistinguishable from
`fun t ω ↦ (W t ω ^ 2 - t) / 2`. -/
theorem exists_indist_brownianIntegrable_itoIntegral_self_indist
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    ∃ W' : ℝ≥0 → Ω → ℝ, W' ≡ᵐ[P] W ∧ BrownianIntegrable ℱ P W' ∧
      hW.itoIntegral W' ≡ᵐ[P] fun t ω ↦ (W t ω ^ 2 - (t : ℝ)) / 2 := by
  obtain ⟨W', hW'_pred, hW'_bm, hW'_filt, hW'_indist⟩ :=
    hW.exists_isStronglyPredictable_isBrownianReal_indist hc
  have hW'_bi := hW'_filt.brownianIntegrable_self hW'_pred
  exact ⟨W', hW'_indist, hW'_bi,
    (hW.itoIntegral_congr_driver_indist hc hW'_filt hW'_bm.cont hW'_indist.symm hW'_bi).trans
      ((hW'_filt.itoIntegral_self_indist hW'_bm.cont hW'_pred).trans
        (hW'_indist.mono fun _ hω t ↦ by dsimp only; rw [hω t]))⟩

end BrownianSelfIntegral

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### Domain-authentic positive and negative `[Nontrivial]` witnesses -/

namespace ProbabilityTheory

/-- **Positive witness on Wiener space**: there exists a nontrivial probability space carrying a
continuous filtered Brownian motion `W` with `LocallyBrownianIntegrable ℱ P W` and
`hW.localItoIntegral W ≡ᵐ[P] fun t ω ↦ (W t ω ^ 2 - t) / 2`. -/
theorem exists_locallyBrownianIntegrable_localItoIntegral_self :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (hW : IsFilteredPreBrownianReal ℱ W P),
      Nontrivial Ω ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧ LocallyBrownianIntegrable ℱ P W ∧
      hW.localItoIntegral W ≡ᵐ[P] fun t ω ↦ (W t ω ^ 2 - (t : ℝ)) / 2 := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hcW : ∀ ω, Continuous (fun t ↦ gluedWienerProcess t ω) := continuous_gluedWienerProcess
  have hWp := (Filtration.stronglyAdapted_natural hm).isStronglyPredictable_of_continuous hcW
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    ℱ, gluedWienerProcess, hW, ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    hcW, (hW.brownianIntegrable_self hWp).locallyBrownianIntegrable,
    hW.localItoIntegral_self_indist (.of_forall hcW) hWp⟩

/-- **Negative witness for `LocallyBrownianIntegrable`**: on `(ℝ, gaussianReal 0 1)`, the
deterministic process `H t _ = (t : ℝ)⁻¹` is strongly predictable yet fails
`LocallyBrownianIntegrable ℱ P H`. -/
theorem exists_isStronglyPredictable_not_locallyBrownianIntegrable :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsStronglyPredictable ℱ H ∧ ¬ LocallyBrownianIntegrable ℱ P H := by
  let mℝ : MeasurableSpace ℝ := inferInstance; let P : @Measure ℝ mℝ := gaussianReal 0 1
  let ℱ : Filtration ℝ≥0 mℝ := ⟨fun _ ↦ mℝ, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  refine ⟨ℝ, mℝ, P, inferInstance, ℱ, fun t _ ↦ (t : ℝ)⁻¹, inferInstance,
    (NNReal.continuous_coe.measurable.inv.comp ℱ.measurable_fst_predictable).stronglyMeasurable,
    fun hlbi ↦ ?_⟩
  obtain ⟨_, hω⟩ := hlbi.ae_integrableOn_sq.exists
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) (nnvolume.restrict (Ioc 0 (1 : ℝ≥0))) =
      volume.restrict (Ioc 0 (1 : ℝ)) := by
    have hsub : Ioc (0 : ℝ) 1 ⊆ range ((↑) : ℝ≥0 → ℝ) := fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc, NNReal.coe_one,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
      Measure.restrict_restrict NNReal.isClosedEmbedding_coe.isClosed_range.measurableSet,
      inter_eq_right.mpr hsub]
  have hint_real : IntegrableOn (fun x : ℝ ↦ x⁻¹ ^ 2) (Ioc 0 1) volume := by
    rw [IntegrableOn, ← hmap, NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff]
    exact hω 1
  have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Ioo 0 1) volume :=
    (hint_real.mono_set Ioo_subset_Ioc_self).congr_fun
      (fun x _ ↦ by
        dsimp only; rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
          zpow_neg, zpow_two, ← sq, inv_pow]) measurableSet_Ioo
  linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hrpow]

end ProbabilityTheory

end
end
