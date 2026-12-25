module

public import Lane_RateUI.Rate

@[expose] public section

/-! §7–8. Uniform small-test estimate on the actual product spaces.
The test may depend on the entire approximating sample, and no stopping
time or predictability condition is required here. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

section Generic
variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

lemma unit_product {g f : E → ℝ} (hg : Integrable g μ)
    (hf : AEStronglyMeasurable f μ) (hb : ∀ᵐ x ∂μ, f x ∈ Icc (0:ℝ) 1) :
    Integrable (fun x => g x * f x) μ := by
  apply hg.mono (hg.aestronglyMeasurable.mul hf)
  filter_upwards [hb] with x hx
  rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg hx.1]
  exact mul_le_of_le_one_right (norm_nonneg _) hx.2

lemma unit_tail [IsFiniteMeasure μ] {g f : E → ℝ} {K : ℝ} (hk : 0 < K)
    (hg : Integrable g μ) (hf : AEStronglyMeasurable f μ)
    (hb : ∀ᵐ x ∂μ, f x ∈ Icc (0:ℝ) 1) :
    (∫ x, g x * f x ∂μ) ≤ (∫ x, tail g K x ∂μ) + K * (∫ x, f x ∂μ) := by
  have h₁ : Integrable f μ := (integrable_const (1:ℝ)).mono' hf (hb.mono fun x hx =>
    (Real.norm_of_nonneg hx.1).le.trans hx.2)
  have h₂ : Integrable (tail g K) μ := hg.indicator₀
    (nullMeasurableSet_lt aemeasurable_const hg.aestronglyMeasurable.aemeasurable)
  rw [← integral_const_mul,← integral_add h₂ (h₁.const_mul K)]
  apply integral_mono_ae (unit_product hg hf hb) (h₂.add (h₁.const_mul _))
  filter_upwards [hb] with x hx
  rw [Pi.add_apply]
  unfold tail
  by_cases h : K < g x
  · rw [ite_eq_left h]
    exact (mul_le_of_le_one_right (hk.trans h).le hx.2).trans
      (le_add_of_nonneg_right (mul_nonneg hk.le hx.1))
  · rw [ite_eq_right h,zero_add]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt h) hx.1

end Generic

variable {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
  {P : (j : ℕ) → Measure (Ω j)} [∀ j, IsProbabilityMeasure (P j)]
  {ℱ : (j : ℕ) → Filtration I (inferInstance : MeasurableSpace (Ω j))}
  {X : (j : ℕ) → Ω j → SkorokhodD01}


theorem testUI_ae (D : ∀ j, Dynamics (P j) (ℱ j) (X j)) (hui : RateUI D)
    (ε : ℝ) (he : 0 < ε) :
    ∃ K > (0:ℝ), ∀ j, ∀ f : Ω j × ℝ → ℝ, AEStronglyMeasurable f ((P j).prod dt₁) →
      (∀ᵐ x ∂(P j).prod dt₁, f x ∈ Icc (0:ℝ) 1) →
      (∫ z, Function.uncurry (D j).d z * f z ∂(P j).prod dt₁)
        ≤ ε + K * (∫ z, f z ∂(P j).prod dt₁) := by
  obtain ⟨K,hk,h⟩ := hui ε he
  refine ⟨K,hk,?_⟩
  intro j f hf hb
  apply (unit_tail (μ:=(P j).prod dt₁) hk (D j).integrable_d hf hb).trans
  apply add_le_add_left
  rw [integral_prod _ (tail_int (D j).integrable_d (D j).measurable_d K)]
  exact h j

theorem testUI (D : ∀ j, Dynamics (P j) (ℱ j) (X j)) (hui : RateUI D)
    (ε : ℝ) (he : 0 < ε) :
    ∃ K > (0:ℝ), ∀ j, ∀ f : Ω j × ℝ → ℝ, Measurable f →
      (∀ z, f z ∈ Icc (0:ℝ) 1) →
      (∫ z, Function.uncurry (D j).d z * f z ∂(P j).prod dt₁)
        ≤ ε + K * (∫ z, f z ∂(P j).prod dt₁) := by
  obtain ⟨K,hk,h⟩ := testUI_ae D hui ε he
  exact ⟨K,hk,fun j f hf hb => h j f hf.aestronglyMeasurable (Eventually.of_forall hb)⟩

theorem bracketTestUI (D : ∀ j, Dynamics (P j) (ℱ j) (X j)) (hui : RateUI D)
    (ε : ℝ) (he : 0 < ε) :
    ∃ K > (0:ℝ), ∀ j, ∀ f : Ω j × ℝ → ℝ, AEStronglyMeasurable f ((P j).prod dt₁) →
      (∀ᵐ x ∂(P j).prod dt₁, f x ∈ Icc (0:ℝ) 1) →
      (∫ z, Function.uncurry (D j).a z * f z ∂(P j).prod dt₁)
        ≤ ε + K * (∫ z, f z ∂(P j).prod dt₁) := by
  obtain ⟨K,hk,h⟩ := bracketUI_of_rateUI D hui ε he
  refine ⟨K,hk,?_⟩
  intro j f hf hb
  apply (unit_tail (μ:=(P j).prod dt₁) hk (D j).integrable_a hf hb).trans
  apply add_le_add_left
  have ht : Integrable (tail (Function.uncurry (D j).a) K) ((P j).prod dt₁) :=
    (D j).integrable_a.indicator₀
      (nullMeasurableSet_lt aemeasurable_const (D j).integrable_a.aestronglyMeasurable.aemeasurable)
  rw [integral_prod _ ht]
  exact h j

end LSV.RateControl
