module

public import LSV.GridDynamics

@[expose] public section

/-!
# §7. Uniform control of increments at delayed stopping times
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace LSV.GridStop

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration I m} {τ τ' : Ω → I} {X : Ω → SkorokhodD01}

def diffClock (d : Ω → ℝ → ℝ) (τ τ' : Ω → I) (ω : Ω) :=
  clock (d ω) (τ' ω) - clock (d ω) (τ ω)

def charge (D : Dynamics P ℱ X) (τ τ' : Ω → I) (ω : Ω) :=
  (D.M (τ' ω) ω - D.M (τ ω) ω)^2 + diffClock D.d τ τ' ω

omit [IsProbabilityMeasure P] in
lemma diffClock_integrable {d : Ω → ℝ → ℝ}
    (hI : Integrable (Function.uncurry d) (rateLaw P))
    (hτ : IsFiniteStoppingTimeOn ℱ τ) (hτ' : IsFiniteStoppingTimeOn ℱ τ') :
    Integrable (diffClock d τ τ') P :=
  (sampled_clock_integrable hI hτ').sub (sampled_clock_integrable hI hτ)

lemma charge_mean (D : Dynamics P ℱ X)
    (hτ : IsFiniteStoppingTimeOn ℱ τ) (hτ' : IsFiniteStoppingTimeOn ℱ τ')
    (hle : τ ≤ τ') :
    Integrable (charge D τ τ') P ∧
    (∫ ω, charge D τ τ' ω ∂P) ≤ 3 * (∫ ω, diffClock D.d τ τ' ω ∂P) := by
  obtain ⟨h1,h2⟩ := sample_isometry D.mart D.square hτ hτ' hle
    (sampled_clock_integrable D.integrable_a hτ) (sampled_clock_integrable D.integrable_a hτ')
  have h3 := diffClock_integrable D.integrable_d hτ hτ'
  have h4 := diffClock_integrable D.integrable_a hτ hτ'
  have h5 : (∫ ω, diffClock D.a τ τ' ω ∂P) ≤ ∫ ω, 2 * diffClock D.d τ τ' ω ∂P := by
    apply integral_mono_ae h4 (h3.const_mul _)
    have hd := D.integrable_d
    have ha := D.integrable_a
    unfold rateLaw at hd ha
    filter_upwards [hd.prod_right_ae, ha.prod_right_ae] with ω hdω haω
    exact bracket_clock (hle ω) hdω haω (D.bracket_le ω)
  refine ⟨h1.add h3, ?_⟩
  unfold charge
  rw [integral_add h1 h3, h2]
  rw [integral_const_mul] at h5
  change (∫ ω, diffClock D.a τ τ' ω ∂P) + _ ≤ _
  linarith

lemma short_charge (D : Dynamics P ℱ X)
    (hτ : IsFiniteStoppingTimeOn ℱ τ) (hτ' : IsFiniteStoppingTimeOn ℱ τ')
    (hle : τ ≤ τ') {δ K : ℝ}
    (hshort : ∀ ω, (τ' ω:ℝ) - (τ ω:ℝ) ≤ δ) (hk : 0 ≤ K) :
    (∫ ω, charge D τ τ' ω ∂P) ≤ 3 * (K * δ + ∫ ω, rateTail (D.d ω) K ∂P) := by
  refine (charge_mean D hτ hτ' hle).2.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have ht := tail_mean_integrable D.integrable_d D.measurable_d K
  calc
    _ ≤ (∫ ω, K * δ + rateTail (D.d ω) K ∂P) := by
      apply integral_mono_ae (diffClock_integrable D.integrable_d hτ hτ')
        ((integrable_const _).add ht)
      have hd := D.integrable_d
      unfold rateLaw at hd
      filter_upwards [hd.prod_right_ae] with ω hdω
      have hm : Measurable (D.d ω) :=
        D.measurable_d.comp (measurable_const.prodMk measurable_id)
      exact (short_clock (hle ω) hdω hm (D.nonnegative ω) hk).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left (hshort ω) hk) _)
    _ = _ := by rw [integral_add (integrable_const _) ht]; simp

/-- The two Markov thresholds in the proof, combined in one positive quantity. -/
def threshold (ε : ℝ) := min ((ε / 2)^2) (ε / 2)

lemma threshold_pos {ε : ℝ} (he : 0 < ε) : 0 < threshold ε :=
  lt_min (sq_pos_of_pos (half_pos he)) (half_pos he)

lemma threshold_le {x y z ε : ℝ} (hx : x = y - z) (hz : 0 ≤ z)
    (hε : ε ≤ |x|) (he : 0 < ε) : threshold ε ≤ y^2 + z := by
  have h : ε ≤ |y| + z := hε.trans (by rw [hx]; simpa [abs_of_nonneg hz] using abs_sub y z)
  rcases le_total (ε / 2) z with h'|h'
  · exact (min_le_right _ _).trans (h'.trans (le_add_of_nonneg_left (sq_nonneg _)))
  · have hy : ε / 2 ≤ |y| := by linarith
    refine (min_le_left _ _).trans ?_
    have h0 : (ε / 2)^2 ≤ |y|^2 := pow_le_pow_left₀ (half_pos he).le hy 2
    rw [sq_abs] at h0
    linarith

theorem increment_probability (D : Dynamics P ℱ X)
    (hτ : IsFiniteStoppingTimeOn ℱ τ) (hτ' : IsFiniteStoppingTimeOn ℱ τ')
    (hle : τ ≤ τ') {δ K ε : ℝ} (hshort : ∀ ω, (τ' ω:ℝ) - (τ ω:ℝ) ≤ δ)
    (hk : 0 ≤ K) (he : 0 < ε) :
    threshold ε * P.real {ω | ε ≤ |X ω (τ' ω) - X ω (τ ω)|} ≤
      3 * (K * δ + ∫ ω, rateTail (D.d ω) K ∂P) := by
  have hd := D.integrable_d
  unfold rateLaw at hd
  have h0 : 0 ≤ᵐ[P] diffClock D.d τ τ' := by
    filter_upwards [hd.prod_right_ae] with ω hdω
    exact clock_nonneg (hle ω) hdω (D.nonnegative ω)
  have h1 : 0 ≤ᵐ[P] charge D τ τ' := by
    filter_upwards [h0] with ω hω
    exact add_nonneg (sq_nonneg _) hω
  have h2 : {ω | ε ≤ |X ω (τ' ω) - X ω (τ ω)|} ≤ᵐ[P]
      {ω | threshold ε ≤ charge D τ τ' ω} := by
    filter_upwards [D.increment, h0] with ω hw hz
    intro hω
    exact threshold_le (by rw [hw, hw]; unfold diffClock; ring) hz hω he
  refine le_trans ?_ (short_charge D hτ hτ' hle hshort hk)
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg h1
    (charge_mean D hτ hτ' hle).1 (threshold ε))
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h2)) (threshold_pos he).le

end LSV.GridStop
