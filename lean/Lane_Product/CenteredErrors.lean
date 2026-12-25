module

public import Lane_Product.Comparison
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Section 8. L¹ errors in changing the two products.

This version truncates the integrable test rather than the product.
The cutoff is chosen only from ζ and ε, before the coarse level n
and before any subsequence is selected.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace LSV.ProductMeasure

variable {α : Type*} [MeasurableSpace α] {Λ : Measure α}
  {ζ f f' g g' a a' : α → ℝ}

/-- Pointwise product or conditional expectation in the unit interval. -/
theorem UnitRow.mul (hf : UnitRow f) (hg : UnitRow g) :
    UnitRow (fun x => f x * g x) := by
  refine ⟨hf.measurable.mul hg.measurable, fun x => ?_⟩
  obtain ⟨hf₀,hf₁⟩ := hf.bound x
  obtain ⟨hg₀,hg₁⟩ := hg.bound x
  exact ⟨mul_nonneg hf₀ hg₀, (mul_le_mul hf₁ hg₁ hg₀ zero_le_one).trans_eq (one_mul _)⟩

theorem UnitRow.integrable [IsFiniteMeasure Λ] (hf : UnitRow f) : Integrable f Λ :=
  (integrable_const (1:ℝ)).mono' hf.measurable.aestronglyMeasurable
    (Eventually.of_forall hf.norm_le)

theorem UnitRow.abs_sub (hf : UnitRow f) (hg : UnitRow g) :
    UnitRow (fun x => |f x - g x|) := by
  refine ⟨continuous_abs.measurable.comp (hf.measurable.sub hg.measurable), fun x => ⟨abs_nonneg _, ?_⟩⟩
  obtain ⟨hf₀,hf₁⟩ := hf.bound x
  obtain ⟨hg₀,hg₁⟩ := hg.bound x
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Shift in the first centered row, second row and limiting first row. -/
def rowError (f f' g g' a a' : α → ℝ) (x : α) :=
  |f x - f' x| + |g x - g' x| + |a x - a' x|

theorem centered_pointwise (hf' : UnitRow f') (hg : UnitRow g) (ha' : UnitRow a')
    (x : α) :
    f x * g x ≤ (f' x * g' x - a' x * g' x) + a x * g x + rowError f f' g g' a a' x := by
  have e (u v : ℝ) (hv : |v| ≤ 1) : u * v ≤ |u| :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hv (abs_nonneg u)).trans_eq (mul_one _))
  have hg₀ : |g x| ≤ 1 := by simpa only [Real.norm_eq_abs] using hg.norm_le x
  have h₁ := e (f x - f' x) (g x) hg₀
  have h₂ := e (g x - g' x) (f' x - a' x) ((hf'.abs_sub ha').bound x).2
  have h₃ := e (a' x - a x) (g x) hg₀
  rw [abs_sub_comm (a' x) (a x)] at h₃
  unfold rowError
  linarith only [h₁,h₂,h₃]

theorem rowError_bounds (hf : UnitRow f) (hf' : UnitRow f')
    (hg : UnitRow g) (hg' : UnitRow g') (ha : UnitRow a) (ha' : UnitRow a') (x : α) :
    0 ≤ rowError f f' g g' a a' x ∧ rowError f f' g g' a a' x ≤ 3 := by
  unfold rowError
  constructor
  · positivity
  · linarith only [((hf.abs_sub hf').bound x).2, ((hg.abs_sub hg').bound x).2,
      ((ha.abs_sub ha').bound x).2]

theorem rowError_integral [IsFiniteMeasure Λ] (hf : UnitRow f) (hf' : UnitRow f')
    (hg : UnitRow g) (hg' : UnitRow g') (ha : UnitRow a) (ha' : UnitRow a') :
    (∫ x, rowError f f' g g' a a' x ∂Λ) =
      (∫ x, |f x - f' x| ∂Λ) + (∫ x, |g x - g' x| ∂Λ) + (∫ x, |a x - a' x| ∂Λ) := by
  have hu := (hf.abs_sub hf').integrable (Λ := Λ)
  have hv := (hg.abs_sub hg').integrable (Λ := Λ)
  have hw := (ha.abs_sub ha').integrable (Λ := Λ)
  unfold rowError
  erw [integral_add (hu.add hv) hw,integral_add hu hv]

def testTail (ζ : α → ℝ) (K : ℝ) (x : α) := max (ζ x - K) 0

theorem testTail_small [IsFiniteMeasure Λ] (hζ : Integrable ζ Λ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ 3 * (∫ x, testTail ζ K x ∂Λ) < ε := by
  have h : Tendsto (fun n : ℕ => ∫ x, testTail ζ (n:ℝ) x ∂Λ) atTop (𝓝 0) := by
    conv_rhs => rw [← show (∫ _ : α, (0:ℝ) ∂Λ) = 0 by simp]
    apply tendsto_integral_of_dominated_convergence (fun x => |ζ x|)
    · intro n
      exact ((hζ.sub (integrable_const (n:ℝ))).sup
        (integrable_const (0:ℝ))).aestronglyMeasurable
    · exact hζ.abs
    · intro n
      apply Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs, testTail,abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [le_abs_self (ζ x),Nat.cast_nonneg (α := ℝ) n]) (abs_nonneg _)
    · apply Eventually.of_forall
      intro x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (ζ x))]
        with n hn
      exact (max_eq_right (sub_nonpos.mpr hn)).symm
  obtain ⟨n,hn,hε⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (h.eventually (gt_mem_nhds (show 0 < ε/3 by linarith)))).exists
  exact ⟨n,by exact_mod_cast hn,by linarith⟩

theorem centered_integral [IsFiniteMeasure Λ] (hζ : Integrable ζ Λ)
    (hζ₀ : ∀ᵐ x ∂Λ, 0 ≤ ζ x)
    (hf : UnitRow f) (hf' : UnitRow f') (hg : UnitRow g) (hg' : UnitRow g')
    (ha : UnitRow a) (ha' : UnitRow a') (K : ℝ) :
    (∫ x, ζ x * (f x * g x) ∂Λ) ≤
      ((∫ x, ζ x * (f' x * g' x) ∂Λ) - (∫ x, (ζ x * a' x) * g' x ∂Λ)) +
      (∫ x, (ζ x * a x) * g x ∂Λ) + K * (∫ x, rowError f f' g g' a a' x ∂Λ) +
      3 * (∫ x, testTail ζ K x ∂Λ) := by
  have hl := (hf.mul hg).mul_right hζ
  have h₁ := (hf'.mul hg').mul_right hζ
  have h₂ := hg'.mul_right (ha'.mul_right hζ)
  have h₃ := hg.mul_right (ha.mul_right hζ)
  have h₄ : Integrable (rowError f f' g g' a a') Λ :=
    (((hf.abs_sub hf').integrable.add (hg.abs_sub hg').integrable).add
      (ha.abs_sub ha').integrable)
  have h₅ : Integrable (testTail ζ K) Λ :=
    (hζ.sub (integrable_const K)).sup (integrable_const (0:ℝ))
  erw [← integral_const_mul, ← integral_const_mul, ← integral_sub h₁ h₂,
    ← integral_add (h₁.sub h₂) h₃, ← integral_add ((h₁.sub h₂).add h₃) (h₄.const_mul K),
    ← integral_add (((h₁.sub h₂).add h₃).add (h₄.const_mul K)) (h₅.const_mul 3)]
  apply integral_mono_ae hl ((((h₁.sub h₂).add h₃).add (h₄.const_mul K)).add (h₅.const_mul 3))
  filter_upwards [hζ₀] with x hx
  obtain ⟨hr₀, hr₁⟩ := rowError_bounds hf hf' hg hg' ha ha' x
  have h₆ := mul_le_mul_of_nonneg_left (centered_pointwise (f := f) (g' := g') (a := a)
    hf' hg ha' x) hx
  have h₇ := mul_le_mul (le_max_left (ζ x - K) 0) hr₁ hr₀ (le_max_right _ _)
  simp only [Pi.add_apply, Pi.sub_apply, testTail]
  linarith only [h₆,h₇]

end LSV.ProductMeasure
