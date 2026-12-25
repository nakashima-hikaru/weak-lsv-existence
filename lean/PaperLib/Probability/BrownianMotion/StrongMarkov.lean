module

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.FunctionalLimit.Donsker

import TauCeti.Probability.Process.StoppingApproximation

/-!
# Strong Markov Property for Filtered Brownian Motion

This module establishes the strong Markov property for a filtered pre-Brownian motion
`hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P` with continuous sample paths at an
almost-surely finite stopping time `τ : Ω → WithTop ℝ≥0` (`IsStoppingTime ℱ τ`):

1. **Shifted process (`ProbabilityTheory.shiftedBrownian`)**:
   `shiftedBrownian W τ t ω := W (t + (τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω`, with definitional
   API, zero-time identity, deterministic-time specialization, and measurability via upward dyadic
   stopping approximation (`TauCeti.dyadicCeilTime`).
2. **Stopped increment factorization**: for every monotone grid `t : Fin (m + 1) → ℝ≥0` and every
   event `A` in the stopped $\sigma$-algebra `hτ.measurableSpace`, the restricted pushforward law
   of the shifted increments equals `P A` times the product law
   `Measure.pi (fun i ↦ gaussianReal 0 (t i.succ - t i.castSucc))`.
3. **Strong Markov theorem**:
   - `TauCeti.Probability.IsFilteredPreBrownianReal.isBrownianReal_shiftedBrownian`: the shifted
     process `shiftedBrownian W τ` is a standard `IsBrownianReal` under `P`.
   - `TauCeti.Probability.IsFilteredPreBrownianReal.indep_shiftedBrownian_stoppedMeasurableSpace`:
     for everywhere-continuous paths, the entire shifted process `ω ↦ (t ↦ shiftedBrownian W τ t ω)`
     is independent of the stopped $\sigma$-algebra `hτ.measurableSpace`.
4. **Domain-authentic Wiener-space witness**: on `stdWienerInfinitePi` with `gluedWienerProcess`
   and the first-passage time `levelPassageTime gluedWienerProcess 1`, `shiftedBrownian` is a
   standard Brownian motion independent of the stopped $\sigma$-algebra.

## Main declarations

* `ProbabilityTheory.shiftedBrownian`, `ProbabilityTheory.shiftedBrownian_def`,
  `ProbabilityTheory.shiftedBrownian_apply`, `ProbabilityTheory.shiftedBrownian_zero`,
  `ProbabilityTheory.shiftedBrownian_const`, `ProbabilityTheory.measurable_shiftedBrownian`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.map_restrict_shiftedBrownian_increments`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.hasLaw_shiftedBrownian_increments`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.isPreBrownianReal_shiftedBrownian`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.isBrownianReal_shiftedBrownian`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.indep_shiftedBrownian_stoppedMeasurableSpace`.
* `ProbabilityTheory.exists_gluedWiener_strongMarkov_witness`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace ProbabilityTheory

section Definition

variable {Ω : Type*}

/-- **Post-stopping shifted process**: given a process `W : ℝ≥0 → Ω → ℝ` and a random time
`τ : Ω → WithTop ℝ≥0`, `shiftedBrownian W τ t ω = W (t + (τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω`.
On the event `{τ < ⊤}`, this is the post-`τ` increment process $t \mapsto W_{t + \tau} - W_\tau$. -/
def shiftedBrownian (W : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  W (t + (τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω

/-- Definitional expansion of `shiftedBrownian` as a function of time and sample point. -/
theorem shiftedBrownian_def (W : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) :
    shiftedBrownian W τ = fun t ω ↦ W (t + (τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω := rfl

/-- Pointwise evaluation of `shiftedBrownian`. -/
@[simp, grind =]
theorem shiftedBrownian_apply (W : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    shiftedBrownian W τ t ω = W (t + (τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω := rfl

/-- The post-stopping shifted process vanishes identically at time `0`. -/
@[grind =]
theorem shiftedBrownian_zero (W : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    shiftedBrownian W τ 0 ω = 0 := by
  simp [shiftedBrownian]

/-- Evaluation of `shiftedBrownian` at a deterministic constant time `t₀`. -/
theorem shiftedBrownian_const (W : ℝ≥0 → Ω → ℝ) (t₀ t : ℝ≥0) (ω : Ω) :
    shiftedBrownian W (fun _ ↦ (t₀ : WithTop ℝ≥0)) t ω = W (t + t₀) ω - W t₀ ω := rfl

end Definition

/-! ### Dyadic stopping-time helpers -/

section DyadicHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private def dyadPoint (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2 ^ n

private lemma dyadPoint_strictMono (n : ℕ) : StrictMono (dyadPoint n) := by
  intro a b hab
  dsimp only [dyadPoint]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by positivity)

private lemma dyadPoint_mono (n : ℕ) : Monotone (dyadPoint n) :=
  (dyadPoint_strictMono n).monotone

private lemma dyadicCeilTime_mem_range_of_ne_top (n : ℕ) {u : WithTop ℝ≥0} (hu : u ≠ ⊤) :
    ∃ k : ℕ, dyadicCeilTime n u = (dyadPoint n k : WithTop ℝ≥0) := by
  cases u with
  | top => exact absurd rfl hu
  | coe r =>
    refine ⟨⌈r * 2 ^ n⌉₊, ?_⟩
    exact dyadicCeilTime_coe n r

private lemma dyadicCeilTime_untopD_tendsto (u : WithTop ℝ≥0) :
    Tendsto (fun n ↦ (dyadicCeilTime n u).untopD 0) atTop (𝓝 (u.untopD 0)) := by
  cases u with
  | top => simp
  | coe r =>
    have htend := tendsto_dyadicCeilTime (r : WithTop ℝ≥0)
    have hcont : ContinuousAt (WithTop.untopD 0) (r : WithTop ℝ≥0) := by
      have heq : (WithTop.untopD (0 : ℝ≥0)) =ᶠ[𝓝 (r : WithTop ℝ≥0)] WithTop.untopA := by
        filter_upwards [isOpen_ne.mem_nhds (WithTop.coe_ne_top (a := r))] with x hx
        cases x with
        | top => exact absurd rfl hx
        | coe _ => rfl
      exact (WithTop.tendsto_untopA (WithTop.coe_ne_top (a := r))).congr' heq.symm
    have hcomp : Tendsto (WithTop.untopD 0 ∘ fun n ↦ dyadicCeilTime n (r : WithTop ℝ≥0))
        atTop (𝓝 ((r : WithTop ℝ≥0).untopD 0)) := hcont.tendsto.comp htend
    exact hcomp

private lemma dyadicCell_eq_zero {τ : Ω → WithTop ℝ≥0} (n : ℕ) :
    {ω | dyadicCeilTime n (τ ω) = (dyadPoint n 0 : WithTop ℝ≥0)} =
      {ω | dyadicCeilTime n (τ ω) ≤ (dyadPoint n 0 : WithTop ℝ≥0)} := by
  ext ω
  simp [dyadPoint]

private lemma dyadicCell_eq_diff {τ : Ω → WithTop ℝ≥0} (n k : ℕ) :
    {ω | dyadicCeilTime n (τ ω) = (dyadPoint n (k + 1) : WithTop ℝ≥0)} =
      {ω | dyadicCeilTime n (τ ω) ≤ (dyadPoint n (k + 1) : WithTop ℝ≥0)} \
        {ω | dyadicCeilTime n (τ ω) ≤ (dyadPoint n k : WithTop ℝ≥0)} := by
  ext ω
  simp only [mem_ofPred_eq, Set.mem_sdiff, not_le]
  constructor
  · intro h
    rw [h]
    exact ⟨le_rfl, WithTop.coe_lt_coe.mpr (dyadPoint_strictMono n (Nat.lt_succ_self k))⟩
  · rintro ⟨hle, hgt⟩
    have hne : τ ω ≠ ⊤ := by
      intro htop
      rw [htop, dyadicCeilTime_top] at hle
      exact WithTop.not_top_le_coe _ hle
    obtain ⟨j, hj⟩ := dyadicCeilTime_mem_range_of_ne_top n hne
    rw [hj] at hle hgt ⊢
    have hj1 : j ≤ k + 1 :=
      (dyadPoint_strictMono n).le_iff_le.mp (WithTop.coe_le_coe.mp hle)
    have hj0 : k < j :=
      (dyadPoint_strictMono n).lt_iff_lt.mp (WithTop.coe_lt_coe.mp hgt)
    have hjk : j = k + 1 := by omega
    rw [hjk]

private lemma measurableSet_inter_dyadicCell {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (n k : ℕ) :
    MeasurableSet[ℱ (dyadPoint n k)]
      (A ∩ {ω | dyadicCeilTime n (τ ω) = (dyadPoint n k : WithTop ℝ≥0)}) := by
  have hτn : IsStoppingTime ℱ (fun ω ↦ dyadicCeilTime n (τ ω)) := hτ.dyadicCeilTime n
  have hA' : MeasurableSet[hτn.measurableSpace] A :=
    hτ.measurableSpace_mono hτn (fun ω ↦ le_dyadicCeilTime n (τ ω)) A hA
  cases k with
  | zero =>
    rw [dyadicCell_eq_zero]
    exact hA'.2 (dyadPoint n 0)
  | succ k =>
    rw [dyadicCell_eq_diff, inter_sdiff_distrib_left]
    exact (hA'.2 (dyadPoint n (k + 1))).diff
      (ℱ.mono (dyadPoint_mono n (Nat.le_succ k)) _ (hA'.2 (dyadPoint n k)))

private lemma measurable_of_countable_disjoint_cover {α : Type*} [MeasurableSpace α]
    {E : ℕ → Set Ω} (hE_meas : ∀ k, MeasurableSet (E k))
    (g : ℕ → Ω → α) (hg : ∀ k, Measurable (g k))
    (g₀ : Ω → α) (hg₀ : Measurable g₀)
    (f : Ω → α) (hf_mem : ∀ k ω, ω ∈ E k → f ω = g k ω)
    (hf_compl : ∀ ω, ω ∉ ⋃ k, E k → f ω = g₀ ω) :
    Measurable f := by
  intro s hs
  have hEq : f ⁻¹' s =
      ((⋃ k, E k)ᶜ ∩ g₀ ⁻¹' s) ∪ ⋃ k, (E k ∩ g k ⁻¹' s) := by
    ext ω
    by_cases hmem : ω ∈ ⋃ k, E k
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, hmem, not_true_eq_false,
        false_and, false_or, mem_iUnion]
      constructor
      · intro hfs
        exact ⟨k, hk, by rwa [← hf_mem k ω hk]⟩
      · rintro ⟨j, hj, hgj⟩
        rwa [hf_mem j ω hj]
    · simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, hmem, not_false_eq_true,
        true_and, mem_iUnion]
      have hnone : ¬ ∃ j, ω ∈ E j ∧ g j ω ∈ s := by
        rintro ⟨j, hj, -⟩
        exact hmem (mem_iUnion.mpr ⟨j, hj⟩)
      simp only [hnone, or_false, hf_compl ω hmem]
  rw [hEq]
  exact ((MeasurableSet.iUnion hE_meas).compl.inter (hg₀ hs)).union
    (MeasurableSet.iUnion fun k ↦ (hE_meas k).inter (hg k hs))

private lemma measurable_eval_dyadicCeil {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_meas : ∀ s, Measurable (W s)) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (n : ℕ) (t : ℝ≥0) :
    Measurable (fun ω ↦ W (t + (dyadicCeilTime n (τ ω)).untopD 0) ω) := by
  let E : ℕ → Set Ω := fun k ↦ {ω | dyadicCeilTime n (τ ω) = (dyadPoint n k : WithTop ℝ≥0)}
  have hE_meas (k : ℕ) : MeasurableSet (E k) := by
    have h := measurableSet_inter_dyadicCell hτ MeasurableSet.univ n k
    simpa only [univ_inter] using ℱ.le (dyadPoint n k) _ h
  refine measurable_of_countable_disjoint_cover hE_meas
    (fun k ω ↦ W (t + dyadPoint n k) ω) (fun k ↦ hW_meas (t + dyadPoint n k))
    (fun ω ↦ W t ω) (hW_meas t) _ ?_ ?_
  · intro k ω hk
    have hEq : dyadicCeilTime n (τ ω) = (dyadPoint n k : WithTop ℝ≥0) := hk
    rw [hEq]
    rfl
  · intro ω hnot
    have htop : τ ω = ⊤ := by
      by_contra hne
      obtain ⟨k, hk⟩ := dyadicCeilTime_mem_range_of_ne_top n hne
      exact hnot (mem_iUnion.mpr ⟨k, hk⟩)
    simp [htop]

/-- If `W` has measurable coordinates and everywhere-continuous sample paths, and `τ` is an
`ℱ`-stopping time, then `shiftedBrownian W τ t` is measurable for every `t : ℝ≥0`. -/
theorem measurable_shiftedBrownian {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_meas : ∀ s, Measurable (W s)) (hcont : ∀ ω, Continuous (W · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) :
    Measurable (shiftedBrownian W τ t) := by
  refine measurable_of_tendsto_metrizable
    (f := fun n ω ↦ W (t + (dyadicCeilTime n (τ ω)).untopD 0) ω -
      W ((dyadicCeilTime n (τ ω)).untopD 0) ω)
    (fun n ↦ (measurable_eval_dyadicCeil hW_meas hτ n t).sub
      (by simpa only [zero_add] using measurable_eval_dyadicCeil hW_meas hτ n 0)) ?_
  rw [tendsto_pi_nhds]
  intro ω
  have htend := dyadicCeilTime_untopD_tendsto (τ ω)
  have h1 : Tendsto (fun n ↦ W (t + (dyadicCeilTime n (τ ω)).untopD 0) ω) atTop
      (𝓝 (W (t + (τ ω).untopD 0) ω)) :=
    ((hcont ω).tendsto _).comp (tendsto_const_nhds.add htend)
  have h2 : Tendsto (fun n ↦ W ((dyadicCeilTime n (τ ω)).untopD 0) ω) atTop
      (𝓝 (W ((τ ω).untopD 0) ω)) :=
    ((hcont ω).tendsto _).comp htend
  exact h1.sub h2

end DyadicHelpers

end ProbabilityTheory

/-! ### Strong Markov factorization and theorem -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section StrongMarkov

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma measure_inter_shifted_increments_det (hW : IsFilteredPreBrownianReal ℱ W P)
    (u : ℝ≥0) :
    ∀ (m : ℕ) (t : Fin (m + 1) → ℝ≥0), Monotone t →
      ∀ (C : Set Ω), MeasurableSet[ℱ u] C →
      ∀ (s : Fin m → Set ℝ), (∀ i, MeasurableSet (s i)) →
        P (C ∩ ⋂ i : Fin m, {ω | W (t i.succ + u) ω - W (t i.castSucc + u) ω ∈ s i}) =
          P C * ∏ i : Fin m, gaussianReal 0 (t i.succ - t i.castSucc) (s i)
  | 0, _, _, C, _, _, _ => by simp
  | m + 1, t, ht, C, hC, s, hs => by
    let t' : Fin (m + 1) → ℝ≥0 := fun j ↦ t j.castSucc
    have ht' : Monotone t' := fun j k hjk ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hjk)
    let s' : Fin m → Set ℝ := fun i ↦ s i.castSucc
    have hs' : ∀ i, MeasurableSet (s' i) := fun i ↦ hs i.castSucc
    let D : Set Ω :=
      C ∩ ⋂ i : Fin m, {ω | W (t' i.succ + u) ω - W (t' i.castSucc + u) ω ∈ s' i}
    let lastEv : Set Ω :=
      {ω | W (t (Fin.last m).succ + u) ω - W (t (Fin.last m).castSucc + u) ω ∈ s (Fin.last m)}
    have hsplit :
        C ∩ ⋂ i : Fin (m + 1), {ω | W (t i.succ + u) ω - W (t i.castSucc + u) ω ∈ s i} =
          D ∩ lastEv := by
      ext ω
      simp only [D, lastEv, mem_inter_iff, mem_iInter, mem_ofPred_eq, t', s',
        Fin.forall_fin_succ']
      tauto
    have hD_meas : MeasurableSet[ℱ (t (Fin.last m).castSucc + u)] D := by
      refine (ℱ.mono le_add_self _ hC).inter (MeasurableSet.iInter fun i ↦ ?_)
      have h1 : t' i.succ + u ≤ t (Fin.last m).castSucc + u :=
        add_le_add (ht (Fin.le_def.mpr (Nat.succ_le_of_lt i.isLt))) le_rfl
      have h2 : t' i.castSucc + u ≤ t (Fin.last m).castSucc + u :=
        add_le_add (ht (Fin.le_def.mpr i.isLt.le)) le_rfl
      have hm1 : Measurable[ℱ (t (Fin.last m).castSucc + u)] (W (t' i.succ + u)) :=
        (hW.adapted _).mono (ℱ.mono h1) le_rfl
      have hm2 : Measurable[ℱ (t (Fin.last m).castSucc + u)] (W (t' i.castSucc + u)) :=
        (hW.adapted _).mono (ℱ.mono h2) le_rfl
      exact (hm1.sub hm2) (hs' i)
    have hle_last : t (Fin.last m).castSucc + u ≤ t (Fin.last m).succ + u :=
      add_le_add (ht (Fin.castSucc_le_succ _)) le_rfl
    have hind : Indep (.comap (W (t (Fin.last m).succ + u) -
        W (t (Fin.last m).castSucc + u)) inferInstance)
        (ℱ (t (Fin.last m).castSucc + u)) P :=
      hW.indep_sub hle_last
    have hlast_meas : MeasurableSet[.comap (W (t (Fin.last m).succ + u) -
        W (t (Fin.last m).castSucc + u)) inferInstance] lastEv :=
      ⟨s (Fin.last m), hs (Fin.last m), rfl⟩
    have hfactor : P (D ∩ lastEv) = P D * P lastEv := by
      rw [Indep_iff] at hind
      rw [inter_comm, hind lastEv D hlast_meas hD_meas, mul_comm]
    have hlaw_last : P lastEv = gaussianReal 0 (t (Fin.last m).succ - t (Fin.last m).castSucc)
        (s (Fin.last m)) := by
      have hsub : (t (Fin.last m).succ + u) - (t (Fin.last m).castSucc + u) =
          t (Fin.last m).succ - t (Fin.last m).castSucc := by
        exact add_tsub_add_eq_tsub_right _ _ _
      have hlaw := hW.toIsPreBrownianReal.hasLaw_sub_of_le hle_last
      rw [hsub] at hlaw
      exact hlaw.measure_eq (hs (Fin.last m))
    have hPD := measure_inter_shifted_increments_det hW u m t' ht' C hC s' hs'
    rw [hsplit, hfactor, hPD, hlaw_last, Fin.prod_univ_castSucc, mul_assoc]
    rfl

private lemma map_restrict_shifted_increments_det (hW : IsFilteredPreBrownianReal ℱ W P)
    (u : ℝ≥0) {m : ℕ} (t : Fin (m + 1) → ℝ≥0) (ht : Monotone t)
    {C : Set Ω} (hC : MeasurableSet[ℱ u] C) :
    (P.restrict C).map
        (fun ω (i : Fin m) ↦ W (t i.succ + u) ω - W (t i.castSucc + u) ω) =
      P C • Measure.pi (fun i : Fin m ↦ gaussianReal 0 (t i.succ - t i.castSucc)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Δ : Ω → Fin m → ℝ := fun ω i ↦ W (t i.succ + u) ω - W (t i.castSucc + u) ω
  have hΔ_meas : Measurable Δ :=
    measurable_pi_iff.mpr fun i ↦
      ((hW.adapted _).mono (ℱ.le _) le_rfl).sub ((hW.adapted _).mono (ℱ.le _) le_rfl)
  let γ : Fin m → Measure ℝ := fun i ↦ gaussianReal 0 (t i.succ - t i.castSucc)
  have hEq : (P.restrict C).map Δ = P C • Measure.pi γ := by
    by_cases hPC : P C = 0
    · have hzero : P.restrict C = 0 := Measure.restrict_eq_zero.mpr hPC
      simp [hzero, hPC]
    · have hPC_top : P C ≠ ⊤ := measure_ne_top P C
      have hprob : IsProbabilityMeasure ((P C)⁻¹ • (P.restrict C)) := by
        constructor
        simp [ENNReal.inv_mul_cancel hPC hPC_top]
      have hpi : ((P C)⁻¹ • (P.restrict C)).map Δ = Measure.pi γ := by
        symm
        refine Measure.pi_eq fun s hs ↦ ?_
        rw [Measure.map_apply hΔ_meas (MeasurableSet.univ_pi hs), smul_apply,
          Measure.restrict_apply (hΔ_meas (MeasurableSet.univ_pi hs)), smul_eq_mul, inter_comm]
        have hpre : Δ ⁻¹' Set.univ.pi s =
            ⋂ i : Fin m, {ω | W (t i.succ + u) ω - W (t i.castSucc + u) ω ∈ s i} := by
          ext ω
          simp [Δ]
        rw [hpre, measure_inter_shifted_increments_det hW u m t ht C hC s hs, ← mul_assoc,
          ENNReal.inv_mul_cancel hPC hPC_top, one_mul]
      refine Measure.ext fun S hS ↦ ?_
      have hS_eq := congrArg (fun ν : Measure (Fin m → ℝ) ↦ ν S) hpi
      rw [Measure.map_apply hΔ_meas hS, smul_apply, smul_eq_mul] at hS_eq
      rw [Measure.map_apply hΔ_meas hS, smul_apply, smul_eq_mul, ← hS_eq, ← mul_assoc,
        ENNReal.mul_inv_cancel hPC hPC_top, one_mul]
  exact hEq

/-- **Strong Markov restricted-law factorization**: for any filtered pre-Brownian motion `W` with
a.s. continuous paths, any a.s. finite `ℱ`-stopping time `τ`, any event `A` in `hτ.measurableSpace`,
and any monotone grid `t : Fin (m + 1) → ℝ≥0`, the restricted pushforward law of the post-`τ`
increment vector equals `P A` times the product of centered Gaussian increment laws. -/
theorem map_restrict_shiftedBrownian_increments (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) {m : ℕ} (t : Fin (m + 1) → ℝ≥0) (ht : Monotone t)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (P.restrict A).map
        (fun ω (i : Fin m) ↦ shiftedBrownian W τ (t i.succ) ω -
          shiftedBrownian W τ (t i.castSucc) ω) =
      P A • Measure.pi (fun i : Fin m ↦ gaussianReal 0 (t i.succ - t i.castSucc)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let γ : Measure (Fin m → ℝ) :=
    Measure.pi (fun i : Fin m ↦ gaussianReal 0 (t i.succ - t i.castSucc))
  let Δn : ℕ → Ω → Fin m → ℝ := fun n ω i ↦
    W (t i.succ + (dyadicCeilTime n (τ ω)).untopD 0) ω -
      W (t i.castSucc + (dyadicCeilTime n (τ ω)).untopD 0) ω
  let Δ : Ω → Fin m → ℝ := fun ω i ↦
    shiftedBrownian W τ (t i.succ) ω - shiftedBrownian W τ (t i.castSucc) ω
  have hW_meas : ∀ s, Measurable (W s) := fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl
  have hΔn_meas (n : ℕ) : Measurable (Δn n) :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_eval_dyadicCeil hW_meas hτ n (t i.succ)).sub
        (measurable_eval_dyadicCeil hW_meas hτ n (t i.castSucc))
  have hΔ_tend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Δn n ω) atTop (𝓝 (Δ ω)) := by
    filter_upwards [hcont] with ω hω
    rw [tendsto_pi_nhds]
    intro i
    have htend := dyadicCeilTime_untopD_tendsto (τ ω)
    have h1 : Tendsto (fun n ↦ W (t i.succ + (dyadicCeilTime n (τ ω)).untopD 0) ω) atTop
        (𝓝 (W (t i.succ + (τ ω).untopD 0) ω)) :=
      (hω.tendsto _).comp (tendsto_const_nhds.add htend)
    have h2 : Tendsto (fun n ↦ W (t i.castSucc + (dyadicCeilTime n (τ ω)).untopD 0) ω) atTop
        (𝓝 (W (t i.castSucc + (τ ω).untopD 0) ω)) :=
      (hω.tendsto _).comp (tendsto_const_nhds.add htend)
    have hsub : W (t i.succ + (τ ω).untopD 0) ω - W (t i.castSucc + (τ ω).untopD 0) ω = Δ ω i := by
      simp only [Δ, shiftedBrownian_apply]
      ring
    simpa only [hsub] using h1.sub h2
  have hΔ_aemeas : AEMeasurable Δ P :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hΔn_meas n).aemeasurable) hΔ_tend
  have hΔ_aemeas_A : AEMeasurable Δ (P.restrict A) := hΔ_aemeas.restrict
  have hint_eq (g : (Fin m → ℝ) →ᵇ ℝ) :
      ∫ x, g x ∂((P.restrict A).map Δ) = ∫ x, g x ∂(P A • γ) := by
    have hg_step (n : ℕ) : ∫ ω in A, g (Δn n ω) ∂P = P.real A * ∫ x, g x ∂γ := by
      let E : ℕ → Set Ω := fun k ↦ {ω | dyadicCeilTime n (τ ω) = (dyadPoint n k : WithTop ℝ≥0)}
      have hE_disj : Pairwise (Function.onFun Disjoint E) := fun j k hjk ↦ by
        rw [Function.onFun, Set.disjoint_left]
        intro ω hωj hωk
        have heq : (dyadPoint n j : WithTop ℝ≥0) = (dyadPoint n k : WithTop ℝ≥0) :=
          hωj.symm.trans hωk
        exact hjk ((dyadPoint_strictMono n).injective (WithTop.coe_injective heq))
      have hAE_filt (k : ℕ) : MeasurableSet[ℱ (dyadPoint n k)] (A ∩ E k) :=
        measurableSet_inter_dyadicCell hτ hA n k
      have hAE_meas (k : ℕ) : MeasurableSet (A ∩ E k) := ℱ.le (dyadPoint n k) _ (hAE_filt k)
      have hAE_disj : Pairwise (Function.onFun Disjoint fun k ↦ A ∩ E k) :=
        fun j k hjk ↦ (hE_disj hjk).mono inter_subset_right inter_subset_right
      have hcover : ∀ᵐ ω ∂P, ω ∈ ⋃ k, E k := by
        filter_upwards [hτ_fin] with ω hω
        obtain ⟨k, hk⟩ := dyadicCeilTime_mem_range_of_ne_top n hω
        exact mem_iUnion.mpr ⟨k, hk⟩
      have hA_ae : (A : Set Ω) =ᵐ[P] ⋃ k, (A ∩ E k) := by
        rw [← inter_iUnion]
        filter_upwards [hcover] with ω hω
        exact ⟨fun h ↦ ⟨h, hω⟩, fun h ↦ h.1⟩
      have hg_int : Integrable (fun ω ↦ g (Δn n ω)) P :=
        Integrable.of_bound (g.continuous.measurable.comp (hΔn_meas n)).aestronglyMeasurable ‖g‖
          (Eventually.of_forall fun ω ↦ g.norm_coe_le_norm _)
      have hterm (k : ℕ) : ∫ ω in A ∩ E k, g (Δn n ω) ∂P = P.real (A ∩ E k) * ∫ x, g x ∂γ := by
        have hcongr : EqOn (fun ω ↦ g (Δn n ω))
            (fun ω ↦ g (fun i ↦ W (t i.succ + dyadPoint n k) ω -
              W (t i.castSucc + dyadPoint n k) ω)) (A ∩ E k) := by
          intro ω hω
          have hk : dyadicCeilTime n (τ ω) = (dyadPoint n k : WithTop ℝ≥0) := hω.2
          exact congrArg g (funext fun i ↦ by dsimp only [Δn]; rw [hk]; rfl)
        rw [setIntegral_congr_fun (hAE_meas k) hcongr]
        have hmap := map_restrict_shifted_increments_det hW (dyadPoint n k) t ht (hAE_filt k)
        have hmeas_k : Measurable (fun ω (i : Fin m) ↦
            W (t i.succ + dyadPoint n k) ω - W (t i.castSucc + dyadPoint n k) ω) :=
          measurable_pi_iff.mpr fun i ↦ (hW_meas _).sub (hW_meas _)
        rw [← integral_map hmeas_k.aemeasurable g.continuous.aestronglyMeasurable, hmap,
          integral_smul_measure]
        simp [Measure.real, smul_eq_mul, γ]
      rw [setIntegral_congr_set hA_ae,
        integral_iUnion hAE_meas hAE_disj hg_int.integrableOn]
      simp_rw [hterm, tsum_mul_right]
      congr 1
      have hsum_P : ∑' k, P (A ∩ E k) = P A := by
        rw [← measure_iUnion hAE_disj hAE_meas, measure_congr hA_ae]
      have hsum_real : ∑' k, P.real (A ∩ E k) = P.real A := by
        simp only [Measure.real]
        rw [← hsum_P]
        exact (ENNReal.tsum_toReal_eq fun k ↦ measure_ne_top P _).symm
      exact hsum_real
    have hlim : Tendsto (fun n ↦ ∫ ω in A, g (Δn n ω) ∂P) atTop (𝓝 (∫ ω in A, g (Δ ω) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
        (fun n ↦ (g.continuous.measurable.comp (hΔn_meas n)).aestronglyMeasurable)
        (integrable_const ‖g‖) (fun n ↦ Eventually.of_forall fun ω ↦ g.norm_coe_le_norm _) ?_
      filter_upwards [ae_restrict_of_ae hΔ_tend] with ω hω
      exact (g.continuous.tendsto _).comp hω
    have hlim_const : Tendsto (fun n ↦ ∫ ω in A, g (Δn n ω) ∂P) atTop
        (𝓝 (P.real A * ∫ x, g x ∂γ)) := by
      simp_rw [hg_step]
      exact tendsto_const_nhds
    have hEq_A : ∫ ω in A, g (Δ ω) ∂P = P.real A * ∫ x, g x ∂γ :=
      tendsto_nhds_unique hlim hlim_const
    rw [integral_map hΔ_aemeas_A g.continuous.aestronglyMeasurable, hEq_A, integral_smul_measure]
    simp [Measure.real, smul_eq_mul]
  have hfin1 : IsFiniteMeasure ((P.restrict A).map Δ) := by
    constructor
    rw [Measure.map_apply_of_aemeasurable hΔ_aemeas_A MeasurableSet.univ]
    exact measure_lt_top _ _
  have hfin2 : IsFiniteMeasure (P A • γ) := by
    constructor
    simp
  let μ₁ : FiniteMeasure (Fin m → ℝ) := ⟨(P.restrict A).map Δ, hfin1⟩
  let μ₂ : FiniteMeasure (Fin m → ℝ) := ⟨P A • γ, hfin2⟩
  exact congrArg Subtype.val (FiniteMeasure.ext_of_forall_integral_eq (μ := μ₁) (ν := μ₂) hint_eq)

/-- The finite-dimensional increment vector of `shiftedBrownian W τ` has the standard product
Gaussian law. -/
theorem hasLaw_shiftedBrownian_increments (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) {m : ℕ} (t : Fin (m + 1) → ℝ≥0) (ht : Monotone t) :
    HasLaw (fun ω (i : Fin m) ↦ shiftedBrownian W τ (t i.succ) ω -
        shiftedBrownian W τ (t i.castSucc) ω)
      (Measure.pi (fun i : Fin m ↦ gaussianReal 0 (t i.succ - t i.castSucc))) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Δn : ℕ → Ω → Fin m → ℝ := fun n ω i ↦
    W (t i.succ + (dyadicCeilTime n (τ ω)).untopD 0) ω -
      W (t i.castSucc + (dyadicCeilTime n (τ ω)).untopD 0) ω
  have hW_meas : ∀ s, Measurable (W s) := fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl
  have hΔ_aemeas : AEMeasurable (fun ω (i : Fin m) ↦ shiftedBrownian W τ (t i.succ) ω -
      shiftedBrownian W τ (t i.castSucc) ω) P := by
    refine aemeasurable_of_tendsto_metrizable_ae atTop (f := Δn)
      (fun n ↦ (measurable_pi_iff.mpr fun (i : Fin m) ↦
        (measurable_eval_dyadicCeil hW_meas hτ n (t i.succ)).sub
          (measurable_eval_dyadicCeil hW_meas hτ n (t i.castSucc))).aemeasurable) ?_
    filter_upwards [hcont] with ω hω
    rw [tendsto_pi_nhds]
    intro i
    have htend := dyadicCeilTime_untopD_tendsto (τ ω)
    have h1 : Tendsto (fun n ↦ W (t i.succ + (dyadicCeilTime n (τ ω)).untopD 0) ω) atTop
        (𝓝 (W (t i.succ + (τ ω).untopD 0) ω)) :=
      (hω.tendsto _).comp (tendsto_const_nhds.add htend)
    have h2 : Tendsto (fun n ↦ W (t i.castSucc + (dyadicCeilTime n (τ ω)).untopD 0) ω) atTop
        (𝓝 (W (t i.castSucc + (τ ω).untopD 0) ω)) :=
      (hω.tendsto _).comp (tendsto_const_nhds.add htend)
    have hsub : W (t i.succ + (τ ω).untopD 0) ω - W (t i.castSucc + (τ ω).untopD 0) ω =
        shiftedBrownian W τ (t i.succ) ω - shiftedBrownian W τ (t i.castSucc) ω := by
      simp only [shiftedBrownian_apply]; ring
    simpa only [hsub] using h1.sub h2
  refine ⟨hΔ_aemeas, ?_⟩
  have h := hW.map_restrict_shiftedBrownian_increments hcont hτ hτ_fin t ht MeasurableSet.univ
  simpa only [Measure.restrict_univ, measure_univ, one_smul] using h

/-- **Strong Markov pre-Brownian property**: for a filtered pre-Brownian motion `W` with a.s.
continuous paths and an a.s. finite `ℱ`-stopping time `τ`, `shiftedBrownian W τ` is a pre-Brownian
motion under `P`. -/
theorem isPreBrownianReal_shiftedBrownian (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    IsPreBrownianReal (shiftedBrownian W τ) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine HasIndepIncrements.isPreBrownianReal_of_hasLaw (fun u ↦ ?_) (fun n t ht ↦ ?_)
  · let t2 : Fin 2 → ℝ≥0 := ![0, u]
    have ht2 : Monotone t2 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [t2]
    have hlaw := hW.hasLaw_shiftedBrownian_increments hcont hτ hτ_fin t2 ht2
    have hproj : HasLaw (fun ω ↦ shiftedBrownian W τ (t2 (0 : Fin 1).succ) ω -
        shiftedBrownian W τ (t2 (0 : Fin 1).castSucc) ω)
        (gaussianReal 0 (t2 (0 : Fin 1).succ - t2 (0 : Fin 1).castSucc)) P := by
      have hmp := measurePreserving_eval
        (fun i : Fin 1 ↦ gaussianReal 0 (t2 i.succ - t2 i.castSucc)) (0 : Fin 1)
      refine ⟨(measurable_pi_apply (0 : Fin 1)).comp_aemeasurable hlaw.aemeasurable, ?_⟩
      have h1 := hmp.map_eq
      rw [← hlaw.map_eq,
        AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable
          hlaw.aemeasurable] at h1
      exact h1
    simp only [t2, Fin.succ_zero_eq_one, Fin.castSucc_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero, shiftedBrownian_zero, sub_zero, tsub_zero] at hproj
    exact hproj
  · have hlaw := hW.hasLaw_shiftedBrownian_increments hcont hτ hτ_fin t ht
    let Δ : Fin n → Ω → ℝ := fun i ω ↦
      shiftedBrownian W τ (t i.succ) ω - shiftedBrownian W τ (t i.castSucc) ω
    have hΔ_ae (i : Fin n) : AEMeasurable (Δ i) P :=
      (measurable_pi_apply i).comp_aemeasurable hlaw.aemeasurable
    have hΔ_map (i : Fin n) : P.map (Δ i) = gaussianReal 0 (t i.succ - t i.castSucc) := by
      have hmp := measurePreserving_eval
        (fun j : Fin n ↦ gaussianReal 0 (t j.succ - t j.castSucc)) i
      have h1 := hmp.map_eq
      rw [← hlaw.map_eq,
        AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
          hlaw.aemeasurable] at h1
      exact h1
    rw [iIndepFun_iff_map_fun_eq_pi_map hΔ_ae]
    simpa only [hΔ_map] using hlaw.map_eq

/-- **Strong Markov Brownian motion theorem**: if `W` is a filtered pre-Brownian motion with a.s.
continuous sample paths and `τ` is an a.s. finite `ℱ`-stopping time, then `shiftedBrownian W τ` is
a standard Brownian motion (`IsBrownianReal`) under `P`. -/
theorem isBrownianReal_shiftedBrownian (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    IsBrownianReal (shiftedBrownian W τ) P where
  toIsPreBrownianReal := hW.isPreBrownianReal_shiftedBrownian hcont hτ hτ_fin
  cont := hcont.mono fun _ hω ↦
    (hω.comp (continuous_id.add continuous_const)).sub continuous_const

/-- **Full strong Markov independence**: if `W` is a filtered pre-Brownian motion with
everywhere-continuous sample paths and `τ` is an a.s. finite `ℱ`-stopping time, then the entire
shifted process `ω ↦ (t ↦ shiftedBrownian W τ t ω)` is independent of the stopped $\sigma$-algebra
`hτ.measurableSpace`. -/
theorem indep_shiftedBrownian_stoppedMeasurableSpace (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    Indep (.comap (fun ω t ↦ shiftedBrownian W τ t ω) inferInstance) hτ.measurableSpace P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hW_meas : ∀ s, Measurable (W s) := fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl
  have hsh_meas : ∀ t, Measurable (shiftedBrownian W τ t) :=
    fun t ↦ measurable_shiftedBrownian hW_meas hcont hτ t
  have hcomap_eq :
      MeasurableSpace.comap (fun ω t ↦ shiftedBrownian W τ t ω) inferInstance =
        ⨆ I : Finset ℝ≥0,
          MeasurableSpace.comap (fun ω (u : I) ↦ shiftedBrownian W τ u ω) inferInstance := by
    apply le_antisymm
    · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun t ↦ ?_
      refine le_iSup_of_le ({t} : Finset ℝ≥0) ?_
      rw [MeasurableSpace.comap_comp]
      have heq : (Function.eval t ∘ fun ω s ↦ shiftedBrownian W τ s ω) =
          (fun x : ({t} : Finset ℝ≥0) → ℝ ↦ x ⟨t, Finset.mem_singleton_self t⟩) ∘
            (fun ω (u : ({t} : Finset ℝ≥0)) ↦ shiftedBrownian W τ u ω) := rfl
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
    · refine iSup_le fun I ↦ ?_
      have heq : (fun ω (u : I) ↦ shiftedBrownian W τ u ω) =
          (fun x : ℝ≥0 → ℝ ↦ fun u : I ↦ x u) ∘ (fun ω t ↦ shiftedBrownian W τ t ω) := rfl
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (measurable_pi_iff.mpr fun u : I ↦ measurable_pi_apply (u : ℝ≥0)).comap_le
  rw [hcomap_eq]
  refine indep_iSup_of_directed_le (fun I ↦ ?_) (fun I ↦ ?_) hτ.measurableSpace_le ?_
  · let J : Finset ℝ≥0 := insert 0 I
    have h0J : (0 : ℝ≥0) ∈ J := Finset.mem_insert_self 0 I
    have hJ_pos : 0 < J.card := Finset.card_pos.mpr ⟨0, h0J⟩
    let m : ℕ := J.card - 1
    have hm : J.card = m + 1 := (Nat.sub_add_cancel hJ_pos).symm
    let e : Fin (m + 1) ↪o ℝ≥0 := J.orderEmbOfFin hm
    have he0 : e 0 = 0 := by
      have h0_range : (0 : ℝ≥0) ∈ Set.range e := by
        rw [J.range_orderEmbOfFin hm]
        exact h0J
      obtain ⟨j, hj⟩ := Set.mem_range.mp h0_range
      have hle : e 0 ≤ 0 := by
        simpa [hj] using e.monotone (Fin.zero_le j)
      exact le_antisymm hle bot_le
    let Δ : Ω → Fin m → ℝ := fun ω i ↦
      shiftedBrownian W τ (e i.succ) ω - shiftedBrownian W τ (e i.castSucc) ω
    have hΔ_meas : Measurable Δ :=
      measurable_pi_iff.mpr fun i ↦ (hsh_meas _).sub (hsh_meas _)
    have hΔ_indep : Indep (.comap Δ inferInstance) hτ.measurableSpace P := by
      rw [Indep_iff]
      rintro _ A ⟨S, hS, rfl⟩ hA
      have hmapA := hW.map_restrict_shiftedBrownian_increments (Eventually.of_forall hcont)
        hτ hτ_fin e e.monotone hA
      have hlaw := hW.hasLaw_shiftedBrownian_increments (Eventually.of_forall hcont)
        hτ hτ_fin e e.monotone
      have hleft : P (Δ ⁻¹' S ∩ A) = ((P.restrict A).map Δ) S := by
        rw [Measure.map_apply hΔ_meas hS, Measure.restrict_apply (hΔ_meas hS)]
      rw [hleft, hmapA, smul_apply, smul_eq_mul, ← hlaw.measure_eq hS, mul_comm]
      rfl
    have hle_comap :
        MeasurableSpace.comap (fun ω (u : I) ↦ shiftedBrownian W τ u ω) inferInstance ≤
          MeasurableSpace.comap Δ inferInstance := by
      let idx : I → Fin (m + 1) := fun u ↦
        (Set.mem_range.mp (by
          rw [J.range_orderEmbOfFin hm]
          exact Finset.mem_insert_of_mem u.2)).choose
      have hidx (u : I) : e (idx u) = u :=
        (Set.mem_range.mp (by
          rw [J.range_orderEmbOfFin hm]
          exact Finset.mem_insert_of_mem u.2)).choose_spec
      let L : (Fin m → ℝ) → (I → ℝ) := fun x u ↦
        ∑ i : Fin m, if i.castSucc < idx u then x i else 0
      have hL_meas : Measurable L :=
        measurable_pi_iff.mpr fun u ↦
          Finset.measurable_sum _ fun i _ ↦ by
            by_cases hlt : i.castSucc < idx u
            · simpa only [hlt, ↓reduceIte] using measurable_pi_apply i
            · simpa only [hlt, ↓reduceIte] using measurable_const
      have hcomp : (fun ω (u : I) ↦ shiftedBrownian W τ u ω) = L ∘ Δ := by
        ext ω u
        dsimp only [Function.comp_apply, L]
        rw [← hidx u]
        have htele (k : ℕ) (hk : k ≤ m) :
            ∑ i : Fin m, (if (i : ℕ) < k then Δ ω i else 0) =
              shiftedBrownian W τ (e ⟨k, Nat.lt_succ_of_le hk⟩) ω := by
          induction k with
          | zero => simp [he0]
          | succ k ih =>
            have hk' : k ≤ m := Nat.le_of_succ_le hk
            have hlt : k < m := hk
            let kFin : Fin m := ⟨k, hlt⟩
            have hsplit : (∑ i : Fin m, if (i : ℕ) < k + 1 then Δ ω i else 0) =
                (∑ i : Fin m, if (i : ℕ) < k then Δ ω i else 0) + Δ ω kFin := by
              rw [← Finset.sum_filter, ← Finset.sum_filter]
              have hfilter : Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k + 1) =
                  insert kFin (Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k)) := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff, kFin]
                omega
              have hnotmem : kFin ∉ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k) := by
                simp [kFin]
              rw [hfilter, Finset.sum_insert hnotmem, add_comm]
            rw [hsplit, ih hk']
            dsimp only [Δ, kFin]
            have hcs : kFin.castSucc = ⟨k, Nat.lt_succ_of_le hk'⟩ := rfl
            have hsc : kFin.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
            rw [hcs, hsc]
            ring
        simpa only [Fin.lt_def, Fin.val_castSucc] using
          (htele (idx u).val (Nat.le_of_lt_succ (idx u).isLt)).symm
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hL_meas.comap_le
    exact indep_of_indep_of_le_left hΔ_indep hle_comap
  · exact (measurable_pi_iff.mpr fun u : I ↦ hsh_meas u).comap_le
  · intro I₁ I₂
    refine ⟨I₁ ∪ I₂, ?_, ?_⟩
    · dsimp only
      have h1 : (fun ω (u : I₁) ↦ shiftedBrownian W τ u ω) =
          (fun x : (I₁ ∪ I₂ : Finset ℝ≥0) → ℝ ↦
            fun u : I₁ ↦ x ⟨u.1, Finset.mem_union_left I₂ u.2⟩) ∘
            (fun ω (u : (I₁ ∪ I₂ : Finset ℝ≥0)) ↦ shiftedBrownian W τ u ω) := rfl
      rw [h1, ← MeasurableSpace.comap_comp]
      have hm1 : Measurable (fun (x : (I₁ ∪ I₂ : Finset ℝ≥0) → ℝ) (u : I₁) ↦
          x ⟨u.1, Finset.mem_union_left I₂ u.2⟩) :=
        measurable_pi_iff.mpr fun u : I₁ ↦
          measurable_pi_apply (⟨u.1, Finset.mem_union_left I₂ u.2⟩ : (I₁ ∪ I₂ : Finset ℝ≥0))
      exact MeasurableSpace.comap_mono hm1.comap_le
    · dsimp only
      have h2 : (fun ω (u : I₂) ↦ shiftedBrownian W τ u ω) =
          (fun x : (I₁ ∪ I₂ : Finset ℝ≥0) → ℝ ↦
            fun u : I₂ ↦ x ⟨u.1, Finset.mem_union_right I₁ u.2⟩) ∘
            (fun ω (u : (I₁ ∪ I₂ : Finset ℝ≥0)) ↦ shiftedBrownian W τ u ω) := rfl
      rw [h2, ← MeasurableSpace.comap_comp]
      have hm2 : Measurable (fun (x : (I₁ ∪ I₂ : Finset ℝ≥0) → ℝ) (u : I₂) ↦
          x ⟨u.1, Finset.mem_union_right I₁ u.2⟩) :=
        measurable_pi_iff.mpr fun u : I₂ ↦
          measurable_pi_apply (⟨u.1, Finset.mem_union_right I₁ u.2⟩ : (I₁ ∪ I₂ : Finset ℝ≥0))
      exact MeasurableSpace.comap_mono hm2.comap_le

end StrongMarkov

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### Domain-authentic Wiener-space witness -/

namespace ProbabilityTheory

/-- **Domain-authentic strong Markov witness on Wiener space**: on `stdWienerInfinitePi` with
`gluedWienerProcess` and the first-passage time `τ = levelPassageTime gluedWienerProcess 1`,
`shiftedBrownian gluedWienerProcess τ` is a standard `IsBrownianReal` independent of the stopped
$\sigma$-algebra `hτ.measurableSpace`. -/
theorem exists_gluedWiener_strongMarkov_witness :
    let hmeas : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ := Filtration.natural gluedWienerProcess hmeas
    let τ := levelPassageTime gluedWienerProcess 1
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      ∃ hτ : IsStoppingTime ℱ τ,
        IsBrownianReal (shiftedBrownian gluedWienerProcess τ) stdWienerInfinitePi ∧
        Indep (.comap (fun ω t ↦ shiftedBrownian gluedWienerProcess τ t ω) inferInstance)
          hτ.measurableSpace stdWienerInfinitePi := by
  intro hmeas ℱ τ
  have hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  have hτ : IsStoppingTime ℱ τ :=
    isStoppingTime_levelPassageTime hW.adapted continuous_gluedWienerProcess 1
  have hτ_meas : Measurable τ :=
    measurable_levelPassageTime measurable_gluedWienerProcess continuous_gluedWienerProcess 1
  have hτ_fin : ∀ᵐ ω ∂stdWienerInfinitePi, τ ω ≠ ⊤ := by
    have hlt : ∀ᵐ ω ∂stdWienerInfinitePi, τ ω < ⊤ :=
      (mem_ae_iff_prob_eq_one (measurableSet_lt hτ_meas measurable_const)).mpr <| by
        simpa [τ, driftedBrownian_zero_one] using
          hW.prob_levelPassageTime_driftedBrownian_lt_top continuous_gluedWienerProcess
            gluedWienerProcess_zero (le_rfl : (0 : ℝ) ≤ 0) one_pos
    exact hlt.mono fun _ h ↦ h.ne
  refine ⟨inferInstance, hτ,
    hW.isBrownianReal_shiftedBrownian (Eventually.of_forall continuous_gluedWienerProcess)
      hτ hτ_fin,
    hW.indep_shiftedBrownian_stoppedMeasurableSpace continuous_gluedWienerProcess hτ hτ_fin⟩

end ProbabilityTheory
