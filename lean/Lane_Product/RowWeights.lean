module

public import Lane_Product.CenteredErrors
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# Section 8. Conditional row contraction under a moving reference measure.

Both raw and size-biased rows are handled by the same identity:
the mass D is the reference rate or the actual rate.  The spatial
averaging operator is only required to preserve the unit sup bound.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace LSV.ProductMeasure

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
  {μ : Measure α} {P : Measure Ω}
  {D z z' : Ω → ℝ} {r r' H H' : α → ℝ}

/-- Unit sup norm tests may have either sign. -/
structure UnitTest (f : α → ℝ) : Prop where
  measurable : Measurable f
  bound : ∀ x, ‖f x‖ ≤ 1

theorem UnitTest.mul_right {f g : α → ℝ} (hg : UnitTest g) (hf : Integrable f μ) :
    Integrable (fun x => f x * g x) μ :=
  hf.mul_bdd hg.measurable.aestronglyMeasurable (Eventually.of_forall hg.bound)

theorem UnitTest.mul_left {f g : α → ℝ} (hg : UnitTest g) (hf : Integrable f μ) :
    Integrable (fun x => g x * f x) μ :=
  hf.bdd_mul hg.measurable.aestronglyMeasurable (Eventually.of_forall hg.bound)

theorem UnitRow.asTest (hf : UnitRow r) : UnitTest r := ⟨hf.measurable,hf.norm_le⟩

def compareSign (r r' : α → ℝ) (x : α) : ℝ := if r' x ≤ r x then 1 else -1

theorem compareSign_test (hr : UnitRow r) (hr' : UnitRow r') :
    UnitTest (compareSign r r') := by
  refine ⟨Measurable.ite (measurableSet_le hr'.measurable hr.measurable)
    measurable_const measurable_const, ?_⟩
  intro x
  unfold compareSign
  split <;> simp

omit [MeasurableSpace α] in
theorem compareSign_eq (r r' : α → ℝ) (x : α) :
    compareSign r r' x * (r x-r' x) = |r x-r' x| := by
  unfold compareSign
  split
  · rename_i h
    rw [one_mul,abs_of_nonneg (sub_nonneg.mpr h)]
  · rename_i h
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h)),neg_one_mul]

/-- A realization of the cell-test averaging operator in formula (8.1).
No regular conditional law is assumed: the defining identities are
stated directly at the level of scalar integrals. -/
structure Averager (α Ω : Type*) [MeasurableSpace α] [MeasurableSpace Ω] where
  apply : (α → ℝ) → Ω → ℝ
  preserve : ∀ g, UnitTest g → UnitTest (apply g)

def RepresentsRow (μ : Measure α) (P : Measure Ω) (A : Averager α Ω)
    (H : α → ℝ) (D z : Ω → ℝ) (r : α → ℝ) : Prop :=
  ∀ g, UnitTest g →
    (∫ x, g x * (H x * r x) ∂μ) = ∫ y, A.apply g y * (D y * z y) ∂P

variable {A : Averager α Ω}

/-- The signed test realizing the L¹ difference is allowed to depend
on both rows but *not* on the latent variable. -/
theorem row_contraction (hr : UnitRow r) (hr' : UnitRow r')
    (hz : UnitRow z) (hz' : UnitRow z')
    (ih : Integrable H μ) (id₀ : Integrable D P)
    (hn : ∀ᵐ y ∂P, 0 ≤ D y)
    (ha : RepresentsRow μ P A H D z r)
    (hb : RepresentsRow μ P A H D z' r') :
    (∫ x, H x * |r x-r' x| ∂μ) ≤ ∫ y, D y * |z y-z' y| ∂P := by
  let g := compareSign r r'
  have hg := compareSign_test hr hr'
  have hk := A.preserve g hg
  have he : (∫ x, H x * |r x-r' x| ∂μ) =
      (∫ x, g x * (H x * r x) ∂μ) - ∫ x, g x * (H x * r' x) ∂μ := by
    rw [← integral_sub (hg.mul_left (hr.mul_right ih)) (hg.mul_left (hr'.mul_right ih))]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change H x * |r x - r' x| = compareSign r r' x * (H x * r x) - compareSign r r' x * (H x * r' x)
    rw [← compareSign_eq r r' x]
    ring
  rw [he,ha g hg,hb g hg,
    ← integral_sub (hk.mul_left (hz.mul_right id₀)) (hk.mul_left (hz'.mul_right id₀))]
  apply integral_mono_ae
    ((hk.mul_left (hz.mul_right id₀)).sub (hk.mul_left (hz'.mul_right id₀)))
    ((hz.abs_sub hz').mul_right id₀)
  filter_upwards [hn] with y hy
  have h₀ := (hk.bound y)
  rw [Real.norm_eq_abs] at h₀
  have h₁ : A.apply g y * (z y - z' y) ≤ |z y - z' y| :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right h₀ (abs_nonneg _)).trans_eq (one_mul _))
  simp only [Pi.sub_apply]
  linarith only [mul_le_mul_of_nonneg_left h₁ hy]

theorem integral_flux {Λ : Measure α}
    (he : Λ = μ.withDensity (fun x => ENNReal.ofReal (H x)))
    (hm : Measurable H) (hn : ∀ᵐ x ∂μ, 0 ≤ H x) (f : α → ℝ) :
    (∫ x, f x ∂Λ) = ∫ x, H x * f x ∂μ := by
  rw [he,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  apply integral_congr_ae
  filter_upwards [hn] with x hx
  rw [ENNReal.toReal_ofReal hx,smul_eq_mul]

theorem row_transfer {Λ : Measure α}
    (he : Λ = μ.withDensity (fun x => ENNReal.ofReal (H x)))
    (hm : Measurable H) (hn₀ : ∀ᵐ x ∂μ, 0 ≤ H x)
    (ih : Integrable H μ) (ih' : Integrable H' μ)
    (hr : UnitRow r) (hr' : UnitRow r')
    (hz : UnitRow z) (hz' : UnitRow z')
    (id₀ : Integrable D P) (hn : ∀ᵐ y ∂P, 0 ≤ D y)
    (ha : RepresentsRow μ P A H' D z r)
    (hb : RepresentsRow μ P A H' D z' r') :
    (∫ x, |r x-r' x| ∂Λ) ≤ (∫ x, |H x-H' x| ∂μ) + ∫ y, D y * |z y-z' y| ∂P := by
  have hd := hr.abs_sub hr'
  have h := row_contraction hr hr' hz hz' ih' id₀ hn ha hb
  rw [integral_flux he hm hn₀]
  refine le_trans ?_ (add_le_add_right h _)
  have hd₀ : Integrable (fun x => |H x-H' x|) μ := (ih.sub ih').abs
  rw [← integral_add hd₀ (hd.mul_right ih')]
  apply integral_mono (hd.mul_right ih) (hd₀.add (hd.mul_right ih'))
  intro x
  have h₁ := mul_le_mul (le_abs_self (H x - H' x)) (hd.bound x).2
    (hd.bound x).1 (abs_nonneg _)
  simp only [Pi.add_apply]
  linarith only [h₁]

end LSV.ProductMeasure
