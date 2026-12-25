module

public import Lane_RateUI.Base

@[expose] public section

/-! The two conditional means in §7, used only through tests against the
current row. All propositions apply equally to a space that changes with j. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop


variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

/-- The notation here means an indicator on a strict upper level set. -/
def tail (f : E → ℝ) (K : ℝ) (x : E) := if K < f x then f x else 0

lemma tail_int {f : E → ℝ} (hi : Integrable f μ) (hm : Measurable f) (K : ℝ) :
    Integrable (tail f K) μ :=
  hi.indicator (measurableSet_lt measurable_const hm)

omit [MeasurableSpace E] in
lemma tail_nn {f : E → ℝ} {K : ℝ} (hk : 0 ≤ K) (x : E) : 0 ≤ tail f K x := by
  unfold tail
  split
  · exact hk.trans (le_of_lt ‹_›)
  · exact le_rfl

def event (s : Set E) (x : E) : ℝ := s.indicator (fun _ => (1:ℝ)) x

lemma event_int [IsFiniteMeasure μ] {s : Set E} (hs : MeasurableSet s) :
    Integrable (event s) μ := (integrable_const _).indicator hs

omit [MeasurableSpace E] in
lemma event_nn (s : Set E) (x : E) : 0 ≤ event s x := by
  classical
  rw [event,Set.indicator_apply]
  split <;> simp

/-- The conditional equalities are stated on just the threshold tests used
below, so that an exact finite-node summation is enough to discharge them. -/
structure Means (μ : Measure E) (v d A m : E → ℝ) : Prop where
  measurable_A : Measurable A
  measurable_m : Measurable m
  integrable_A : Integrable A μ
  integrable_m : Integrable m μ
  positive_m : ∀ᵐ x ∂μ, 0 < m x
  factor : ∀ᵐ x ∂μ, d x = (A x / m x) * v x
  test_v : ∀ δ : ℝ, (∫ x, {y | m y < δ}.indicator v x ∂μ)
      = ∫ x, {y | m y < δ}.indicator m x ∂μ
  test_d : ∀ K : ℝ, (∫ x, {y | K < A y / m y}.indicator d x ∂μ)
      = ∫ x, {y | K < A y / m y}.indicator A x ∂μ

namespace Means

variable {v d A m : E → ℝ} (H : Means μ v d A m)
include H

lemma small_set (δ : ℝ) : MeasurableSet {x | m x < δ} :=
  measurableSet_lt H.measurable_m measurable_const

lemma big_set (K : ℝ) : MeasurableSet {x | K < A x / m x} :=
  measurableSet_lt measurable_const (H.measurable_A.div H.measurable_m)

variable [IsFiniteMeasure μ]

/-- Formula (smallMeans), without a global lower bound on v or m. -/
theorem smallMeans (hv : Measurable v) (hi : Integrable v μ)
    (hp : ∀ᵐ x ∂μ, 0 ≤ v x) {δ : ℝ} (hδ : 0 < δ) :
    (∫ x, event {y | m y < δ} x ∂μ) ≤ 2 * ∫ x, event {y | v y ≤ 2 * δ} x ∂μ := by
  let s := {y | m y < δ}
  let r := {y | v y ≤ 2*δ}
  have hs : MeasurableSet s := H.small_set _
  have hr : MeasurableSet r := measurableSet_le hv measurable_const
  have h : (∫ x, δ * event s x ∂μ) ≤
      ∫ x, 2 * δ * event r x + (s.indicator v x - s.indicator m x) ∂μ := by
    apply integral_mono_ae ((event_int hs).const_mul _)
      (((event_int hr).const_mul _).add ((hi.indicator hs).sub (H.integrable_m.indicator hs)))
    filter_upwards [hp] with x hx
    by_cases h : m x < δ
    · have h1 : x ∈ s := h
      change δ * event s x ≤ 2 * δ * event r x + (s.indicator v x - s.indicator m x)
      rw [event,indicator_of_mem h1,indicator_of_mem h1,indicator_of_mem h1,event]
      by_cases h2 : v x ≤ 2 * δ
      · rw [indicator_of_mem (show x ∈ r from h2)]
        linarith
      · rw [indicator_of_notMem (show x ∉ r from h2)]
        linarith
    · have h1 : x ∉ s := h
      change δ * event s x ≤ 2 * δ * event r x + (s.indicator v x - s.indicator m x)
      rw [event,indicator_of_notMem h1,indicator_of_notMem h1,indicator_of_notMem h1]
      simpa using mul_nonneg (by positivity : 0 ≤ 2*δ) (event_nn r x)
  have he : (∫ x, s.indicator v x ∂μ) = ∫ x, s.indicator m x ∂μ := H.test_v δ
  erw [integral_add ((event_int hr).const_mul _) ((hi.indicator hs).sub
    (H.integrable_m.indicator hs)),integral_sub (hi.indicator hs) (H.integrable_m.indicator hs),
    he, sub_self, add_zero,integral_const_mul,integral_const_mul] at h
  apply (mul_le_mul_iff_right₀ hδ).mp
  change δ * (∫ x, event s x ∂μ) ≤ δ * (2 * ∫ x, event r x ∂μ)
  linarith

theorem smallMeans_pen {g : E → ℝ} (hv : Measurable v) (hi : Integrable v μ)
    (hp : ∀ᵐ x ∂μ, 0 ≤ v x) (hg : Integrable g μ) (hgv : g ≤ᵐ[μ] v)
    {K : ℝ} (hK : 0 < K) :
    (∫ x, event {y | m y < 1 / (4 * K)} x ∂μ) ≤ 4 * ∫ x, pen K (g x) ∂μ := by
  let δ := 1 / (4*K)
  have hδ : 0 < δ := by unfold δ; positivity
  have h := H.smallMeans hv hi hp hδ
  have hu : (∫ x, event {y | v y ≤ 2 * δ} x ∂μ) ≤ ∫ x, 2 * pen K (g x) ∂μ := by
    apply integral_mono_ae (event_int (measurableSet_le hv measurable_const))
      ((pen_int hg K).const_mul _)
    filter_upwards [hgv] with x hx
    rw [event,indicator_apply]
    split
    · next hy =>
      have h1 : v x ≤ 2 * δ := hy
      have he : K * (2*δ) = 1/2 := by unfold δ; field_simp; ring
      have h2 := mul_le_mul_of_nonneg_left (hx.trans h1) hK.le
      linarith [pen_lo K (g x)]
    · exact mul_nonneg (by norm_num) (pen_nonneg _ _)
  rw [integral_const_mul] at hu
  change (∫ x, event {y | m y < δ} x ∂μ) ≤ _
  linarith

theorem ratio_tail {L K : ℝ} (hL : 0 < L) (hK : 0 < K) :
    (∫ x, {y | L*(4*K) < A y / m y}.indicator d x ∂μ) ≤
      (∫ x, tail A L x ∂μ) + L * ∫ x, event {y | m y < 1 / (4*K)} x ∂μ := by
  rw [H.test_d, ← integral_const_mul, ← integral_add (tail_int H.integrable_A H.measurable_A _)
      ((event_int (H.small_set _)).const_mul _)]
  apply integral_mono_ae (H.integrable_A.indicator (H.big_set _))
    ((tail_int H.integrable_A H.measurable_A _).add ((event_int (H.small_set _)).const_mul _))
  filter_upwards [H.positive_m] with x hx
  change {y | L*(4*K) < A y / m y}.indicator A x ≤ tail A L x + L * event {y | m y < 1 / (4*K)} x
  have hn := mul_nonneg hL.le (event_nn {y | m y < 1 / (4*K)} x)
  rw [indicator_apply]
  split
  · next hy =>
    have h := (lt_div_iff₀ hx).mp (show L*(4*K) < A x / m x from hy)
    by_cases ha : L < A x
    · simp only [tail,ha,ite_true]
      linarith
    · have hb : m x < 1 / (4*K) := by
        rw [lt_div_iff₀ (by positivity : 0 < 4*K)]
        apply (mul_lt_mul_iff_right₀ hL).mp
        linarith
      rw [event,indicator_of_mem (show x ∈ {y | m y < 1 / (4*K)} from hb)]
      simp only [tail,ha,ite_false]
      linarith
  · exact add_nonneg (tail_nn hL.le x) hn

end Means
end LSV.RateControl
