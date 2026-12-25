/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
The auxiliary rigidity argument. Extend the one-sided quadratic inequality to bounded Borel
functions without assuming the two measures are dominated by a product
law. Only their equal marginals are used for the L1 estimate.
-/
module

public import Lane_Rigidity.Collapse
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Rigidity

variable {α : Type*} [MeasurableSpace α]
  {κ : Measure α} [IsFiniteMeasure κ]
  {S L : Measure (α × α)} [IsFiniteMeasure S] [IsFiniteMeasure L]

def squareTest (f : α → ℝ) (p : α × α) := f p.1 * f p.2

theorem square_integrable (μ : Measure (α × α)) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Integrable (squareTest f) μ := by
  refine bounded_integrable _ ((hf.comp measurable_fst).mul (hf.comp measurable_snd))
    (B := B*B) fun p => ?_
  rw [squareTest,abs_mul]
  exact mul_le_mul (hb p.1) (hb p.2) (abs_nonneg _) ((abs_nonneg _).trans (hb p.2))

theorem unit_abs {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1) : |x| ≤ 1 := by
  rw [abs_of_nonneg h.1]
  exact h.2

omit [IsFiniteMeasure κ] in
theorem marginal_integral {f : α → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) (h₁ : L.fst = κ) (h₂ : L.snd = κ) :
    Integrable (fun p => f p.1 + f p.2) L ∧
    (∫ p, f p.1 + f p.2 ∂L) = 2 * ∫ x, f x ∂κ := by
  have hi : Integrable (fun p => f p.1) L :=
    bounded_integrable _ (hf.comp measurable_fst) fun p => hb p.1
  have hj : Integrable (fun p => f p.2) L :=
    bounded_integrable _ (hf.comp measurable_snd) fun p => hb p.2
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
    ← integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,
    ← Measure.fst,← Measure.snd,h₁,h₂,two_mul]

omit [IsFiniteMeasure κ] in
theorem square_lipschitz {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg₀ : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (h₁ : L.fst = κ) (h₂ : L.snd = κ) :
    |(∫ p, squareTest f p ∂L) - (∫ p, squareTest g p ∂L)| ≤
      2 * ∫ x, ‖f x - g x‖ ∂κ := by
  have hi := square_integrable L hf (fun x => unit_abs (hf₀ x))
  have hj := square_integrable L hg (fun x => unit_abs (hg₀ x))
  have hb (x : α) : |‖f x - g x‖| ≤ 2 := by
    rw [abs_of_nonneg (norm_nonneg _),Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [unit_abs (hf₀ x), unit_abs (hg₀ x)])
  obtain ⟨hd,he⟩ := marginal_integral (hf.sub hg).norm hb h₁ h₂
  erw [← he, ← integral_sub hi hj, ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (hi.sub hj).norm hd
  intro p
  change ‖f p.1 * f p.2 - g p.1 * g p.2‖ ≤ ‖f p.1 - g p.1‖ + ‖f p.2 - g p.2‖
  rw [show f p.1 * f p.2 - g p.1 * g p.2 =
    (f p.1 - g p.1)*f p.2 + g p.1*(f p.2-g p.2) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Real.norm_eq_abs (f p.2),Real.norm_eq_abs (g p.1)]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (unit_abs (hf₀ p.2)))
    (mul_le_of_le_one_left (norm_nonneg _) (unit_abs (hg₀ p.1)))

omit [IsFiniteMeasure κ] in
/-- Shifting a test introduces only its two linear marginal terms and
the total mass. Both cancel against the defect. -/
theorem shift_square {f : α → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) (h₁ : L.fst = κ) (h₂ : L.snd = κ) (b : ℝ) (hz : b ≠ 0) :
    ((2*b)^2) * (∫ p, squareTest (fun x => (f x+b)/(2*b)) p ∂L) =
      (∫ p, squareTest f p ∂L) + b * (2 * ∫ x, f x ∂κ) + κ.real univ • b^2 := by
  obtain ⟨hi,he⟩ := marginal_integral hf hb h₁ h₂
  have hs := square_integrable L hf hb
  have hu : L.real univ = κ.real univ := by
    rw [← h₁,Measure.real,Measure.real,Measure.fst_univ]
  erw [← integral_const_mul,← he,← integral_const_mul,← integral_add hs (hi.const_mul b),
    ← hu,← integral_const,← integral_add (hs.add (hi.const_mul b)) (integrable_const _)]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    simp only [Pi.add_apply,squareTest]
    field_simp
    ring

omit [IsFiniteMeasure κ] in
theorem defect_all_of_unit (h₁ : L.fst = κ) (h₂ : L.snd = κ)
    (h₃ : S.fst = κ) (h₄ : S.snd = κ)
    (h : ∀ f : α → ℝ, Measurable f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      (∫ p, squareTest f p ∂L) ≤ ∫ p, squareTest f p ∂S)
    (f : α → ℝ) (hf : Measurable f) (hb : ∃ B, ∀ x, |f x| ≤ B) :
    (∫ p, squareTest f p ∂L) ≤ ∫ p, squareTest f p ∂S := by
  obtain ⟨B,hB⟩ := hb
  let b := |B| + 1
  have hp : 0 < b := by unfold b; positivity
  have hb' (x : α) : |f x| ≤ b := (hB x).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  let g := fun x => (f x+b)/(2*b)
  have hg : Measurable g := (hf.add measurable_const).div measurable_const
  have hg' (x : α) : 0 ≤ g x ∧ g x ≤ 1 := by
    obtain ⟨hlo,hhi⟩ := abs_le.mp (hb' x)
    have h₀ : 0 < 2*b := by positivity
    exact ⟨div_nonneg (by linarith) h₀.le,(div_le_iff₀ h₀).mpr (by linarith)⟩
  have hle := mul_le_mul_of_nonneg_left (h g hg hg') (sq_nonneg (2*b))
  have hl := shift_square hf hB h₁ h₂ b hp.ne'
  have hs := shift_square hf hB h₃ h₄ b hp.ne'
  unfold g at hle
  rw [hl,hs] at hle
  exact le_of_add_le_add_right (le_of_add_le_add_right hle)

variable [TopologicalSpace α] [NormalSpace α] [BorelSpace α] [κ.WeaklyRegular]

theorem clamp_unit {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (z : ℝ) :
    ‖x - max 0 (min 1 z)‖ ≤ ‖x - z‖ := by
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  rcases le_or_gt z 0 with hz|hz
  · rw [min_eq_right (hz.trans zero_le_one),max_eq_left hz,sub_zero,
      abs_of_nonneg hx.1,abs_of_nonneg (sub_nonneg.mpr (hz.trans hx.1))]
    linarith
  rcases le_or_gt z 1 with hz'|hz'
  · rw [min_eq_right hz',max_eq_right hz.le]
  · rw [min_eq_left hz'.le,max_eq_right zero_le_one,abs_of_nonpos (sub_nonpos.mpr hx.2),
      abs_of_nonpos (sub_nonpos.mpr (hx.2.trans hz'.le))]
    linarith

/-- Passage from continuous tests in [0,1] to all bounded real Borel tests. -/
theorem defect_borel (h₁ : L.fst = κ) (h₂ : L.snd = κ)
    (h₃ : S.fst = κ) (h₄ : S.snd = κ)
    (h : ∀ f : α → ℝ, Continuous f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      (∫ p, squareTest f p ∂L) ≤ ∫ p, squareTest f p ∂S)
    (f : α → ℝ) (hf : Measurable f) (hb : ∃ B, ∀ x, |f x| ≤ B) :
    (∫ p, squareTest f p ∂L) ≤ ∫ p, squareTest f p ∂S := by
  apply defect_all_of_unit h₁ h₂ h₃ h₄ _ f hf hb
  intro u hu hu'
  apply le_of_forall_pos_le_add
  intro ε hε
  have hi := bounded_integrable κ hu fun x => unit_abs (hu' x)
  obtain ⟨g,hg,hgi⟩ := hi.exists_boundedContinuous_integral_sub_le
    (show 0 < ε/4 by positivity)
  let v := fun x => max 0 (min 1 (g x))
  have hc : Continuous v := continuous_const.max (continuous_const.min g.continuous)
  have hv (x : α) : 0 ≤ v x ∧ v x ≤ 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have hv' := bounded_integrable κ hc.measurable fun x => unit_abs (hv x)
  have hdiff : (∫ x, ‖u x-v x‖ ∂κ) ≤ ε/4 :=
    (integral_mono (hi.sub hv').norm (hi.sub hgi).norm fun x => clamp_unit (hu' x) _).trans hg
  have hl := (abs_le.mp (square_lipschitz hu hc.measurable hu' hv h₁ h₂)).2
  have hs := (abs_le.mp (square_lipschitz hu hc.measurable hu' hv h₃ h₄)).1
  linarith [h v hc hv]

end LSV.Rigidity
