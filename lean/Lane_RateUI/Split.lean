module

public import Lane_RateUI.ClockTail

@[expose] public section

/-! Decomposition into the two exceptional sets and a normalized L¹ tail. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop


variable {E : Type*}

/-- Deterministic inequality used to split the rate. -/
lemma split_point {d v c b L K N : ℝ} (hd : 0 ≤ d) (hv : 0 < v)
    (hc : 0 < c) (he : d = b * v) (hL : 0 < L) (hK : 0 < K) (_hn : 0 < N) :
    (if 2*(L*K)*N < d then d else 0) ≤
      (if L < b then d else 0) + (if K < c then d else 0) + 2*(L*K) * pen N (v/c) := by
  have hb : 0 ≤ if L < b then d else 0 := by split <;> simp [hd]
  have hC : 0 ≤ if K < c then d else 0 := by split <;> simp [hd]
  have hu := mul_nonneg (show 0 ≤ 2*(L*K) by positivity) (pen_nonneg N (v/c))
  split
  · next h =>
    by_cases h1 : L < b
    · rw [ite_eq_left h1]
      linarith
    by_cases h2 : K < c
    · rw [ite_eq_left h2]
      linarith
    have hf : d ≤ L*K*(v/c) := by
      calc
        _ ≤ L * v := he.le.trans (mul_le_mul_of_nonneg_right (le_of_not_gt h1) hv.le)
        _ = L * c * (v/c) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_of_not_gt h2) hL.le) (div_pos hv hc).le
    have hp := mul_le_mul_of_nonneg_left (pen_hi N (v/c)) (show 0 ≤ 2*(L*K) by positivity)
    linarith
  · exact add_nonneg (add_nonneg hb hC) hu

variable [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]

lemma split_integral {d v c b : E → ℝ} (hm : Measurable d) (hi : Integrable d μ)
    (hnn : ∀ x, 0 ≤ d x) (hv : ∀ x, 0 < v x) (hc : ∀ x, 0 < c x)
    (hcm : Measurable c) (hbm : Measurable b)
    (he : ∀ᵐ x ∂μ, d x = b x * v x)
    (hg : Integrable (fun x => v x / c x) μ)
    {L K N : ℝ} (hL : 0 < L) (hK : 0 < K) (hn : 0 < N) :
    (∫ x, tail d (2*(L*K)*N) x ∂μ) ≤
    (∫ x, {y | L < b y}.indicator d x ∂μ) +
    (∫ x, {y | K < c y}.indicator d x ∂μ) +
    2*(L*K) * ∫ x, pen N (v x / c x) ∂μ := by
  have h1 := hi.indicator (measurableSet_lt (measurable_const (a:=L)) hbm)
  have h2 := hi.indicator (measurableSet_lt (measurable_const (a:=K)) hcm)
  have h3 := (pen_int hg N).const_mul (2*(L*K))
  erw [← integral_const_mul,← integral_add h1 h2, ← integral_add (h1.add h2) h3]
  refine integral_mono_ae (tail_int hi hm _) ((h1.add h2).add h3) ?_
  filter_upwards [he] with x hx
  exact split_point (hnn x) (hv x) (hc x) hx hL hK hn

variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Z}
  {ℱ : Filtration I mΩ} {X : Ω → SkorokhodD01}

/-- The pulled-back step on the time-grid law. -/
def stepAt (S : Steps Q) (j : ℕ) (B : Ω → Z) (p : Ω × ℝ) : ℝ :=
  S.step j (B p.1) p.2

omit mΩ in
lemma step_pos (S : Steps Q) (j : ℕ) (B : Ω → Z) (p : Ω × ℝ) :
    0 < stepAt S j B p := S.positive_step j _ _

lemma step_meas (S : Steps Q) (j : ℕ) {B : Ω → Z} (hb : MeasurePreserving B P Q) :
    Measurable (stepAt S j B) :=
  (S.measurable_step j).comp (hb.prod (MeasurePreserving.id dt₁)).measurable

lemma step_integrable (S : Steps Q) (j : ℕ) {B : Ω → Z} (hb : MeasurePreserving B P Q) :
    Integrable (stepAt S j B) (P.prod dt₁) :=
  ((hb.prod (MeasurePreserving.id dt₁)).integrable_comp (S.step_int j).aestronglyMeasurable).mpr
    (S.step_int j)

variable [IsFiniteMeasure Q]

lemma normalized_integrable (S : Steps Q) (j : ℕ) {B : Ω → Z}
    (hb : MeasurePreserving B P Q) :
    Integrable (fun x : Ω × ℝ => stepAt S j B x / S.C (B x.1)) (P.prod dt₁) :=
  ((hb.prod (MeasurePreserving.id dt₁)).integrable_comp
    (S.integrable_step_div j).aestronglyMeasurable).mpr (S.integrable_step_div j)

lemma normalized_integral (S : Steps Q) (j : ℕ) {B : Ω → Z}
    (hb : MeasurePreserving B P Q) (K : ℝ) :
    (∫ x : Ω × ℝ, pen K (stepAt S j B x / S.C (B x.1)) ∂P.prod dt₁) =
      ∫ x, pen K (S.normalized (S.step j) x) ∂Q.prod dt₁ :=
  pull_integral (hb.prod (MeasurePreserving.id dt₁)) (pen_int (S.integrable_step_div j) K)

lemma pull_small (S : Steps Q) (j : ℕ) {B : Ω → Z} (hb : MeasurePreserving B P Q)
    {m A d : Ω × ℝ → ℝ} (h : Means (P.prod dt₁) (stepAt S j B) d A m)
    {K : ℝ} (hK : 0 < K) :
    (∫ x, event {y | m y < 1 / (4*K)} x ∂P.prod dt₁) ≤
      4 * ∫ x, pen K (S.normalized (S.step j) x) ∂Q.prod dt₁ := by
  rw [← normalized_integral S j hb]
  apply h.smallMeans_pen (step_meas S j hb) (step_integrable S j hb)
    (Eventually.of_forall fun x => (step_pos S j B x).le) (normalized_integrable S j hb) _ hK
  refine Eventually.of_forall fun x => ?_
  exact div_le_self (step_pos S j B x).le (S.one_le_C _)

theorem rate_split (D : Dynamics P ℱ X) (S : Steps Q) (j : ℕ) {B : Ω → Z}
    (hb : MeasurePreserving B P Q) {m A : Ω × ℝ → ℝ}
    (h : Means (P.prod dt₁) (stepAt S j B) (Function.uncurry D.d) A m)
    {Λ : ℝ} (hm : (∫ p, Function.uncurry D.d p ∂rateLaw P) ≤ Λ)
    {L K C₀ N : ℝ} (hL : 0 < L) (hK : 0 < K) (hC : 0 < C₀) (hN : 0 < N) :
    (∫ ω, rateTail (D.d ω) (2*(L*(4*K)*C₀)*N) ∂P) ≤
      ((∫ x, tail A L x ∂P.prod dt₁) +
       L * (4 * ∫ z, pen K (S.normalized (S.step j) z) ∂Q.prod dt₁)) +
       Real.sqrt (4*Λ+2) * Real.sqrt (∫ z, if C₀ < S.C z then (1:ℝ) else 0 ∂Q) +
       2*(L*(4*K)*C₀) * ∫ z, pen N (S.normalized (S.step j) z) ∂Q.prod dt₁ := by
  let R := L*(4*K)
  have hR : 0 < R := by unfold R; positivity
  have h1 := split_integral (μ:=P.prod dt₁) (c:=fun x : Ω × ℝ => S.C (B x.1))
    (b:=fun x => A x / m x) D.measurable_d D.integrable_d
    (fun x => D.nonnegative _ _) (step_pos S j B) (fun _ => S.C_pos _)
    (S.measurable_C.comp (hb.measurable.comp measurable_fst))
    (h.measurable_A.div h.measurable_m) h.factor (normalized_integrable S j hb) hR hC hN
  rw [normalized_integral S j hb,
    integral_prod _ (tail_int (μ:=P.prod dt₁) D.integrable_d D.measurable_d _)] at h1
  exact h1.trans (add_le_add (add_le_add ((h.ratio_tail hL hK).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pull_small S j hb h hK) hL.le)))
    (normalizer_bound D S hb hm C₀)) le_rfl)

end LSV.RateControl
