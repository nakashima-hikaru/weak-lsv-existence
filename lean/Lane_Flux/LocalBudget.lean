module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess

@[expose] public section

/-!
# §2. Localization of the reference stochastic integral

The localization is in the raw Brownian filtration. We retain the event
that the localizing time is zero: the corresponding stopped value is
zero, not an evaluation of the integrand at a positive time.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal
namespace LSV.BernsteinGrid

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

lemma local_samples (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (h0 : M 0 =ᵐ[P] 0) (t : ℝ≥0) :
    ∃ Z : ℕ → Ω → ℝ,
      (∀ n, Integrable (Z n) P ∧ (∫ ω, Z n ω ∂P) = 0 ∧
        ∀ ω, Z n ω = 0 ∨ ∃ s ≤ t, Z n ω = M s ω) ∧
      ∀ᵐ ω ∂P, ∀ᶠ n in atTop, Z n ω = M t ω := by
  obtain ⟨τ,hτ,hs⟩ := hM
  let Y (n : ℕ) := stoppedProcess
    (fun i ↦ {ω | ⊥ < τ n ω}.indicator (M i)) (τ n)
  refine ⟨fun n ↦ Y n t,?_,?_⟩
  · intro n
    have hm : Martingale (Y n) ℱ P := hs n
    refine ⟨hm.integrable _, ?_, ?_⟩
    · have he : Y n 0 =ᵐ[P] 0 := by
        filter_upwards [h0] with ω hω
        have hb : ((0:ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω := bot_le
        dsimp only [Y]; rw [stoppedProcess_eq_of_le hb]
        by_cases h : ⊥ < τ n ω
        · exact (indicator_of_mem (show ω ∈ {ω | ⊥ < τ n ω} from h) _).trans hω
        · exact indicator_of_notMem (show ω ∉ {ω | ⊥ < τ n ω} from h) _
      have hz := hm.setIntegral_eq (show (0:ℝ≥0) ≤ t from bot_le) MeasurableSet.univ
      rw [Measure.restrict_univ] at hz
      rw [← hz,integral_congr_ae he]
      simp
    · intro ω
      by_cases h : (t : WithTop ℝ≥0) ≤ τ n ω
      · dsimp only [Y]; rw [stoppedProcess_eq_of_le h]
        by_cases h' : ⊥ < τ n ω
        · exact Or.inr ⟨t,le_rfl,indicator_of_mem h' _⟩
        · exact Or.inl (indicator_of_notMem h' _)
      · have h' := le_of_not_ge h
        dsimp only [Y]; rw [stoppedProcess_eq_of_ge h']
        by_cases h'' : ⊥ < τ n ω
        · refine Or.inr ⟨(τ n ω).untopA,?_,indicator_of_mem h'' _⟩
          exact WithTop.untopA_le h'
        · exact Or.inl (indicator_of_notMem h'' _)
  · filter_upwards [hτ.tendsto_top] with ω hω
    filter_upwards [hω.eventually (lt_mem_nhds (WithTop.coe_lt_top t))] with n hn
    have ht : (t : WithTop ℝ≥0) < τ n ω := hn
    dsimp only [Y]; rw [stoppedProcess_eq_of_le ht.le]
    exact indicator_of_mem (show ω ∈ {ω | ⊥ < τ n ω} from bot_lt_of_lt ht) _

lemma local_mean_zero (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (h0 : M 0 =ᵐ[P] 0) (t : ℝ≥0) {B : Ω → ℝ} (hi : Integrable B P)
    (hb : ∀ᵐ ω ∂P, ∀ s ≤ t, |M s ω| ≤ B ω) :
    (∫ ω, M t ω ∂P) = 0 := by
  obtain ⟨Z,hZ,ht⟩ := local_samples hM h0 t
  have h : Tendsto (fun n ↦ ∫ ω, Z n ω ∂P) atTop (𝓝 (∫ ω, M t ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence B
      (fun n ↦ (hZ n).1.1) hi ?_ ?_
    · intro n
      filter_upwards [hb] with ω hω
      rw [Real.norm_eq_abs]
      rcases (hZ n).2.2 ω with h|⟨s,hs,h⟩
      · rw [h,abs_zero]
        exact (abs_nonneg _).trans (hω t le_rfl)
      · rw [h]
        exact hω s hs
    · exact ht.mono fun _ h ↦ tendsto_const_nhds.congr' (h.mono fun _ hh ↦ hh.symm)
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun n ↦ (hZ n).2.1.symm)

lemma local_nonnegative_budget (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (h0 : M 0 =ᵐ[P] 0) (t : ℝ≥0) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ᵐ ω ∂P, ∀ s ≤ t, 0 ≤ c + M s ω) :
    (∫⁻ ω, ENNReal.ofReal (c + M t ω) ∂P) ≤ ENNReal.ofReal c := by
  obtain ⟨Z,hZ,ht⟩ := local_samples hM h0 t
  let f (n : ℕ) (ω : Ω) := ENNReal.ofReal (c + Z n ω)
  have HI (n : ℕ) : Integrable (fun ω ↦ c + Z n ω) P :=
    (integrable_const _).add (hZ n).1
  have he (n : ℕ) : (∫⁻ ω, f n ω ∂P) = ENNReal.ofReal c := by
    have hnn : 0 ≤ᵐ[P] (fun ω ↦ c + Z n ω) := by
      filter_upwards [hb] with ω hω
      change 0 ≤ c + Z n ω
      rcases (hZ n).2.2 ω with h|⟨s,hs,h⟩
      · rw [h,add_zero]
        exact hc
      · rw [h]
        exact hω s hs
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal (HI n) hnn,
      integral_add (integrable_const _) (hZ n).1, (hZ n).2.1]
    simp
  have hF := lintegral_liminf_le' (u := atTop) (μ := P) (f := f)
    (fun n ↦ (HI n).aemeasurable.ennreal_ofReal)
  simp_rw [he] at hF
  rw [liminf_const] at hF
  refine le_trans (lintegral_mono_ae ?_) hF
  filter_upwards [ht] with ω hω
  have h : Tendsto (fun n ↦ f n ω) atTop (𝓝 (ENNReal.ofReal (c + M t ω))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with n hn
    simp only [f,hn]
  exact h.liminf_eq.ge

end LSV.BernsteinGrid
