module

public import LSV.GridTight
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Simultaneous estimates at zero and infinity for a positive L¹-convergent family. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop


variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]

/-- A decreasing continuous penalty. The linear lower-end piece will be
tested against the conditional means, avoiding conditioning on null rows. -/
def pen (K x : ℝ) := max (x - K) 0 + max (1 - K*x) 0

lemma pen_nonneg (K x : ℝ) : 0 ≤ pen K x :=
  add_nonneg (le_max_right _ _) (le_max_right _ _)

lemma pen_hi (K x : ℝ) : x - K ≤ pen K x :=
  (le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _))

lemma pen_lo (K x : ℝ) : 1 - K*x ≤ pen K x :=
  (le_max_left _ _).trans (le_add_of_nonneg_left (le_max_right _ _))

lemma pen_anti {K L x : ℝ} (hx : 0 ≤ x) (h : K ≤ L) : pen L x ≤ pen K x :=
  add_le_add (max_le_max (sub_le_sub_left h x) le_rfl)
    (max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right h hx) 1) le_rfl)

lemma pen_lip {K : ℝ} (hk : 0 ≤ K) (x y : ℝ) :
    pen K x ≤ pen K y + (1+K) * ‖x-y‖ := by
  have h := (le_abs_self _).trans (abs_max_sub_max_le_abs (x-K) (y-K) 0)
  have h' := (le_abs_self _).trans (abs_max_sub_max_le_abs (1-K*x) (1-K*y) 0)
  rw [show (x-K)-(y-K)=x-y by ring] at h
  rw [show 1-K*x-(1-K*y)=-(K*(x-y)) by ring, abs_neg, abs_mul, abs_of_nonneg hk] at h'
  unfold pen
  rw [Real.norm_eq_abs]
  linarith

lemma pen_int {f : S → ℝ} (hf : Integrable f μ) (K : ℝ) :
    Integrable (fun x => pen K (f x)) μ :=
  (hf.sub (integrable_const K)).pos_part.add
    ((integrable_const 1).sub (hf.const_mul K)).pos_part

lemma pen_lim {f : S → ℝ} (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, 0 < f x) :
    Tendsto (fun n : ℕ => ∫ x, pen n (f x) ∂μ) atTop (𝓝 0) := by
  have hu : (0:ℝ) = ∫ _ : S, (0:ℝ) ∂μ := by simp
  conv_rhs => rw [hu]
  apply tendsto_integral_of_dominated_convergence (fun x => pen 0 (f x))
    (fun n => (pen_int hf n).aestronglyMeasurable) (pen_int hf 0)
  · intro n
    filter_upwards [hp] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (pen_nonneg _ _)]
    exact pen_anti hx.le (Nat.cast_nonneg n)
  · filter_upwards [hp] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x)),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / f x))] with n h₁ h₂
    have hm : 1 ≤ (n:ℝ) * f x := (div_le_iff₀ hx).mp h₂
    simp only [pen, max_eq_right (sub_nonpos.mpr h₁), max_eq_right (sub_nonpos.mpr hm), add_zero]

theorem uniform_pen {f : S → ℝ} {g : ℕ → S → ℝ}
    (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, 0 < f x)
    (hg : ∀ i, Integrable (g i) μ) (hgp : ∀ i, ∀ᵐ x ∂μ, 0 < g i x)
    (hc : Tendsto (fun i => ∫ x, ‖g i x - f x‖ ∂μ) atTop (𝓝 0))
    {e : ℝ} (he : 0 < e) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ i, (∫ x, pen K (g i x) ∂μ) ≤ e := by
  obtain ⟨k,hk⟩ := ((pen_lim hf hp).eventually_le_const (half_pos he)).exists
  have hk' : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hlim := hc.const_mul (1+(k:ℝ))
  rw [mul_zero] at hlim
  obtain ⟨j,hj⟩ := eventually_atTop.mp (hlim.eventually_le_const (half_pos he))
  have htail : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Iio j, (∫ x, pen n (g i x) ∂μ) ≤ e :=
    (eventually_all_finite (finite_Iio j)).mpr fun i _ =>
      (pen_lim (hg i) (hgp i)).eventually_le_const he
  obtain ⟨n,hn,hkn,h1⟩ := (htail.and ((eventually_ge_atTop k).and (eventually_ge_atTop 1))).exists
  refine ⟨n,by exact_mod_cast h1, fun i => ?_⟩
  rcases lt_or_ge i j with hij | hij
  · exact hn i hij
  have hu : Integrable (fun x => (1+(k:ℝ)) * ‖g i x - f x‖) μ := ((hg i).sub hf).norm.const_mul (1+(k:ℝ))
  calc
    _ ≤ ∫ x, pen k (f x) + (1+(k:ℝ)) * ‖g i x - f x‖ ∂μ := by
      apply integral_mono_ae (pen_int (hg i) n) ((pen_int hf k).add hu)
      filter_upwards [hgp i] with x hx
      exact (pen_anti hx.le (Nat.cast_le.mpr hkn)).trans (pen_lip hk' _ _)
    _ ≤ e := by
      rw [integral_add (pen_int hf k) hu,integral_const_mul]
      linarith [hj i hij]

lemma upper_lim {f : S → ℝ} (hf : Integrable f μ) :
    Tendsto (fun n : ℕ => ∫ x, max (f x - (n:ℝ)) 0 ∂μ) atTop (𝓝 0) := by
  have hu : (0:ℝ) = ∫ _ : S, (0:ℝ) ∂μ := by simp
  conv_rhs => rw [hu]
  apply tendsto_integral_of_dominated_convergence (fun x => max (f x) 0)
    (fun n => (hf.sub (integrable_const (n:ℝ))).pos_part.aestronglyMeasurable) hf.pos_part
  · intro n
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (sub_le_self _ (Nat.cast_nonneg n)) le_rfl
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))] with n hn
    exact (max_eq_right (sub_nonpos.mpr hn)).symm

lemma mass_lim {f : S → ℝ} (hf : Measurable f) :
    Tendsto (fun n : ℕ => ∫ x, if (n:ℝ) < f x then (1:ℝ) else 0 ∂μ) atTop (𝓝 0) := by
  have hu : (0:ℝ) = ∫ _ : S, (0:ℝ) ∂μ := by simp
  conv_rhs => rw [hu]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) _ (integrable_const _)
  · intro n
    refine Eventually.of_forall fun x => ?_
    split <;> simp
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))] with n hn
    simp only [not_lt.mpr hn, ite_false]
  · intro n
    exact (measurable_const.ite (measurableSet_lt measurable_const hf) measurable_const).aestronglyMeasurable

end LSV.RateControl
