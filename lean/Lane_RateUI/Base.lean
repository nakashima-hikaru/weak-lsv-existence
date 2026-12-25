module

public import Lane_RateUI.Tails

@[expose] public section

/-! The random normalizer in Section 7. Only pathwise integrability of the
target label is used; no global first or inverse moment of v is required. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop


abbrev dt₁ := volume.restrict (Ioc (0:ℝ) 1)

variable {Z : Type*} [MeasurableSpace Z] {Q : Measure Z}

/-- A common base, with hypotheses on its §6 approximants and target. -/
structure Steps (Q : Measure Z) where
  v : Z → ℝ → ℝ
  step : ℕ → Z → ℝ → ℝ
  measurable_v : Measurable (Function.uncurry v)
  measurable_step : ∀ j, Measurable (Function.uncurry (step j))
  positive_v : ∀ᵐ z ∂Q.prod dt₁, 0 < v z.1 z.2
  positive_step : ∀ j z t, 0 < step j z t
  step_int : ∀ j, Integrable (Function.uncurry (step j)) (Q.prod dt₁)
  section_int : ∀ j z, Integrable (step j z) dt₁
  target_int : ∀ᵐ z ∂Q, Integrable (v z) dt₁
  limit : ∀ᵐ z ∂Q, Tendsto
    (fun j => ∫ t, ‖step j z t - v z t‖ ∂dt₁) atTop (𝓝 0)

namespace Steps

variable (S : Steps Q)

/-- The outer max only chooses a convenient representative off the
almost-sure set of bounded sequences. -/
def C (z : Z) : ℝ := 1 + max 0 (⨆ j, ∫ t, S.step j z t ∂dt₁)

lemma one_le_C (z : Z) : 1 ≤ S.C z := le_add_of_nonneg_right (le_max_left _ _)
lemma C_pos (z : Z) : 0 < S.C z := zero_lt_one.trans_le (S.one_le_C z)

lemma measurable_C : Measurable S.C :=
  (measurable_const (a := (1:ℝ))).add ((measurable_const (a := (0:ℝ))).max
    (Measurable.iSup fun j => ((S.measurable_step j).stronglyMeasurable.integral_prod_right
      (ν := dt₁)).measurable))

theorem path_mass_limit :
    ∀ᵐ z ∂Q, Tendsto (fun j => ∫ t, S.step j z t ∂dt₁) atTop
      (𝓝 (∫ t, S.v z t ∂dt₁)) := by
  filter_upwards [S.limit,S.target_int] with z hl hi
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun j => norm_nonneg _)
  intro j
  change ‖(∫ t, S.step j z t ∂dt₁) - (∫ t, S.v z t ∂dt₁)‖ ≤ _
  rw [← integral_sub (S.section_int j z) hi]
  exact norm_integral_le_integral_norm _

theorem C_spec : ∀ᵐ z ∂Q,
    S.C z = 1 + (⨆ j, ∫ t, S.step j z t ∂dt₁) ∧
    (∀ j, (∫ t, S.step j z t ∂dt₁) ≤ S.C z) ∧
    (∫ t, S.v z t ∂dt₁) ≤ S.C z := by
  filter_upwards [S.path_mass_limit] with z hz
  have h := le_ciSup hz.bddAbove_range
  have h0 : 0 ≤ (∫ t, S.step 0 z t ∂dt₁) :=
    integral_nonneg fun t => (S.positive_step 0 z t).le
  have he : S.C z = 1 + (⨆ j, ∫ t, S.step j z t ∂dt₁) := by
    unfold C
    rw [max_eq_right (h0.trans (h 0))]
  have hb (j : ℕ) : (∫ t, S.step j z t ∂dt₁) ≤ S.C z := by
    rw [he]
    exact (h j).trans (le_add_of_nonneg_left zero_le_one)
  exact ⟨he, hb, le_of_tendsto hz (Eventually.of_forall hb)⟩

def normalized (f : Z → ℝ → ℝ) (p : Z × ℝ) : ℝ := f p.1 p.2 / S.C p.1

lemma norm_meas {f : Z → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (S.normalized f) := hf.div (S.measurable_C.comp measurable_fst)

lemma norm_section {f : Z → ℝ → ℝ} {z : Z} (hp : ∀ᵐ t ∂dt₁, 0 ≤ f z t)
    (hb : (∫ t, f z t ∂dt₁) ≤ S.C z) :
    (∫ t, ‖S.normalized f (z,t)‖ ∂dt₁) ≤ 1 := by
  have he : (∫ t, ‖S.normalized f (z,t)‖ ∂dt₁) = ∫ t, f z t / S.C z ∂dt₁ := by
    apply integral_congr_ae
    filter_upwards [hp] with t ht
    exact Real.norm_of_nonneg (div_nonneg ht (S.C_pos z).le)
  rw [he,integral_div]
  exact (div_le_one (S.C_pos z)).mpr hb

variable [IsFiniteMeasure Q]

theorem norm_integrable {f : Z → ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    (hp : ∀ᵐ p ∂Q.prod dt₁, 0 < f p.1 p.2)
    (hi : ∀ᵐ z ∂Q, Integrable (f z) dt₁)
    (hb : ∀ᵐ z ∂Q, (∫ t, f z t ∂dt₁) ≤ S.C z) :
    Integrable (S.normalized f) (Q.prod dt₁) := by
  have hm := (S.norm_meas hf).stronglyMeasurable
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [hi] with z hz
    exact hz.div_const (S.C z)
  · apply (integrable_const (1:ℝ)).mono' hm.norm.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hb,Measure.ae_ae_of_ae_prod hp] with z hz hzp
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact S.norm_section (f := f) (hzp.mono fun _ h => h.le) hz

lemma integrable_step_div (j : ℕ) :
    Integrable (S.normalized (S.step j)) (Q.prod dt₁) :=
  S.norm_integrable (S.measurable_step j) (Eventually.of_forall fun _ => S.positive_step j _ _)
    (Eventually.of_forall (S.section_int j)) (S.C_spec.mono fun _ h => h.2.1 j)

lemma integrable_v_div : Integrable (S.normalized S.v) (Q.prod dt₁) :=
  S.norm_integrable S.measurable_v S.positive_v S.target_int (S.C_spec.mono fun _ h => h.2.2)

/-- §7 after (smallMeans): pathwise L¹ convergence turns into genuine
product L¹ convergence after division by the common random C. -/
theorem normalized_L1 :
    Tendsto (fun j => ∫ p, ‖S.normalized (S.step j) p - S.normalized S.v p‖ ∂Q.prod dt₁)
      atTop (𝓝 0) := by
  let err (j : ℕ) (z : Z) :=
    ∫ t, ‖S.normalized (S.step j) (z,t) - S.normalized S.v (z,t)‖ ∂dt₁
  have he (j) (z) : err j z = (∫ t, ‖S.step j z t - S.v z t‖ ∂dt₁) / S.C z := by
    unfold err normalized
    simp only [← sub_div, norm_div, Real.norm_of_nonneg (S.C_pos z).le, integral_div]
  have hi (j) : Integrable (fun p => ‖S.normalized (S.step j) p - S.normalized S.v p‖)
      (Q.prod dt₁) := ((S.integrable_step_div j).sub S.integrable_v_div).norm
  have hu : Tendsto (fun j => ∫ z, err j z ∂Q) atTop (𝓝 (∫ _ : Z, (0:ℝ) ∂Q)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (2:ℝ))
      (fun j => (hi j).integral_prod_left.aestronglyMeasurable) (integrable_const _)
    · intro j
      filter_upwards [S.C_spec, S.target_int, Measure.ae_ae_of_ae_prod S.positive_v] with z hc hv hp
      change ‖err j z‖ ≤ 2
      rw [he,Real.norm_of_nonneg (div_nonneg (integral_nonneg (fun _ => norm_nonneg _))
        (S.C_pos z).le)]
      apply (div_le_iff₀ (S.C_pos z)).mpr
      calc
        _ ≤ ∫ t, S.step j z t + S.v z t ∂dt₁ := by
          apply integral_mono_ae ((S.section_int j z).sub hv).norm ((S.section_int j z).add hv)
          filter_upwards [hp] with t ht
          have h := norm_sub_le (S.step j z t) (S.v z t)
          rwa [Real.norm_of_nonneg (S.positive_step j z t).le, Real.norm_of_nonneg ht.le] at h
        _ ≤ _ := by
          rw [integral_add (S.section_int j z) hv]
          linarith [hc.2.1 j,hc.2.2]
    · filter_upwards [S.limit] with z hz
      change Tendsto (fun j => err j z) atTop (𝓝 0)
      simp only [he]
      simpa only [zero_div] using hz.div_const (S.C z)
  rw [integral_zero] at hu
  exact hu.congr' (Eventually.of_forall fun j => (integral_prod _ (hi j)).symm)

theorem normalized_pen {e : ℝ} (he : 0 < e) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ j, (∫ p, pen K (S.normalized (S.step j) p) ∂Q.prod dt₁) ≤ e :=
  uniform_pen S.integrable_v_div
    (S.positive_v.mono fun p hp => div_pos hp (S.C_pos p.1))
    S.integrable_step_div (fun j => Eventually.of_forall fun p =>
      div_pos (S.positive_step j _ _) (S.C_pos p.1)) S.normalized_L1 he

end Steps
end LSV.RateControl
