module

public import Lane_RateUI.Reference
public import Lane_Product.TwoScale

@[expose] public section

/-! §7 to §8. Pass both equi-integrable rates to the two-scale argument,
including subsequences and both orders of the space-time product. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.ProductMeasure

section Operations
variable {E : ℕ → Type*} [∀ j, MeasurableSpace (E j)]
  {μ : (j : ℕ) → Measure (E j)}

lemma reindex_tails {g : (j : ℕ) → E j → ℝ} (ht : RateTails μ g) (φ : ℕ → ℕ) :
    RateTails (fun j => μ (φ j)) (fun j => g (φ j)) := by
  intro ε he
  obtain ⟨K,hk,h⟩ := ht ε he
  exact ⟨K,hk,fun j => h (φ j)⟩

lemma swap_tails [∀ j, SFinite (μ j)] {g : (j : ℕ) → E j × ℝ → ℝ}
    (ht : RateTails (fun j => (μ j).prod dt₁) g) :
    RateTails (fun j => dt₁.prod (μ j)) (fun j z => g j z.swap) := by
  intro ε he
  obtain ⟨K,hk,h⟩ := ht ε he
  refine ⟨K,hk,fun j => ?_⟩
  rw [← integral_prod_swap (μ := dt₁) (ν := μ j)]
  exact h j

end Operations

variable {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
  {P : (j : ℕ) → Measure (Ω j)} [∀ j, IsProbabilityMeasure (P j)]
  {ℱ : (j : ℕ) → Filtration I (inferInstance : MeasurableSpace (Ω j))}
  {X : (j : ℕ) → Ω j → SkorokhodD01}


theorem drift_tails (D : ∀ j, Dynamics (P j) (ℱ j) (X j)) (hui : RateUI D) :
    RateTails (fun j => (P j).prod dt₁) (fun j => Function.uncurry (D j).d) := by
  intro ε he
  obtain ⟨K,hk,h⟩ := hui ε he
  refine ⟨K,hk,fun j => ?_⟩
  change (∫ z, tail (Function.uncurry (D j).d) K z ∂(P j).prod dt₁) ≤ _
  rw [integral_prod _ (tail_int (D j).integrable_d (D j).measurable_d K)]
  exact h j

theorem bracket_tails (D : ∀ j, Dynamics (P j) (ℱ j) (X j)) (hui : RateUI D) :
    RateTails (fun j => (P j).prod dt₁) (fun j => Function.uncurry (D j).a) := by
  intro ε he
  obtain ⟨K,hk,h⟩ := bracketUI_of_rateUI D hui ε he
  refine ⟨K,hk,fun j => ?_⟩
  have ht : Integrable (tail (Function.uncurry (D j).a) K) ((P j).prod dt₁) :=
    (D j).integrable_a.indicator₀
      (nullMeasurableSet_lt aemeasurable_const (D j).integrable_a.aestronglyMeasurable.aemeasurable)
  change (∫ z, tail (Function.uncurry (D j).a) K z ∂(P j).prod dt₁) ≤ _
  rw [integral_prod _ ht]
  exact h j

theorem active_tails (R : Reference) {N : ℕ → ℕ}
    {U A : (j : ℕ) → Ω j × ℝ → ℝ} (hN : ∀ j, 0 < N j)
    (hm : ∀ j, Measurable (A j)) (hi : ∀ j, Integrable (A j) ((P j).prod dt₁))
    (hr : ∀ j, R.Rows (P j) (N j) (U j) (A j)) :
    RateTails (fun j => (P j).prod dt₁) A :=
  R.refUI hN hr hm hi

end LSV.RateControl
