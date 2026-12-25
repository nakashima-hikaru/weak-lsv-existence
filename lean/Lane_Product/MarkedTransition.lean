module

public import Lane_Product.MarkedSlice
public import LSV.GridTransitions
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section

/-!
# From the conditional Poisson transition to marked subflows.

The mark is allowed to depend on the whole past, not just the current
node and current label. This is where the lagged coarse test is used.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace LSV.ProductMeasure.Spread
open BernsteinGrid Coarse

variable {N : ℕ} {ι Ω : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {past : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Block ι N} {K₀ : Ω → Node N} {I : Ω → ι} {g : Ω → ℝ}

def initialMark (P : Measure Ω) (K₀ : Ω → Node N) (I : Ω → ι) (g : Ω → ℝ)
    (k : Node N) (i : ι) := ∫ w in {w | K₀ w = k ∧ I w = i}, g w ∂P

def markedFlow (B : Block ι N) (P : Measure Ω) (K₀ : Ω → Node N) (I : Ω → ι)
    (g : Ω → ℝ) := Coarse.evolve B.K (initialMark P K₀ I g)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem markedFlow_subflow (hg : UnitRow g)
    (h₀ : ∀ k i, P.real {w | K₀ w = k ∧ I w = i} = B.m k i) :
    Subflow B (markedFlow B P K₀ I g) := by
  refine subflow_of_transitions (fun i k₀ t _ k => B.K_nonnegative i k₀ t k) B.transitions ?_
  intro k i
  constructor
  · exact integral_nonneg fun w => (hg.bound w).1
  · rw [← h₀,← setIntegral_one_eq_measureReal]
    exact integral_mono (hg.integrable (Λ := P)).integrableOn (integrable_const _) (fun w => (hg.bound w).2)

/-- Test a single next-node event against a past-measurable mark. -/
theorem markedFlow_identity {Kt : Ω → Node N} {t : ℝ} (hp : past ≤ mΩ)
    (hk : Measurable[past] K₀) (hi : Measurable[past] I)
    (hg : Measurable[past] g) (hu : UnitRow g) (ht : Measurable Kt)
    (he : ∀ k : Node N, P[fun w => if Kt w = k then (1:ℝ) else 0 | past] =ᵐ[P]
      fun w => B.K (I w) (K₀ w) t k) :
    MarkedSlice P Kt I g (markedFlow B P K₀ I g) t := by
  classical
  have hm (k : Node N) (i : ι) : MeasurableSet {w | Kt w = k ∧ I w = i} :=
    (measurableSet_eq_fun ht measurable_const).inter
      (measurableSet_eq_fun (hi.mono hp le_rfl) measurable_const)
  refine ⟨hm,hu.integrable,?_⟩
  intro k i
  let f := fun w => if Kt w = k then (1:ℝ) else 0
  let z := {w | I w = i}.indicator g
  have hz : Measurable[past] z := hg.indicator (measurableSet_eq_fun hi measurable_const)
  have hfi : Integrable f P := by
    apply ((integrable_const (μ := P) (1:ℝ)).indicator
      (measurableSet_eq_fun ht (measurable_const (a:=k)))).congr
    exact Eventually.of_forall fun w => by
      by_cases h : Kt w = k <;> simp [f,h]
  have hprod : z*f = {w | Kt w = k ∧ I w = i}.indicator g := by
    funext w
    by_cases hk' : Kt w = k <;> by_cases hi' : I w = i <;> simp [z,f,hk',hi']
  have hzi : Integrable (z*f) P := by
    rw [hprod]
    exact hu.integrable.indicator (hm k i)
  have hpow := condExp_mul_of_stronglyMeasurable_left hz.stronglyMeasurable hzi hfi
  rw [← integral_indicator (hm k i),← hprod,← integral_condExp hp,integral_congr_ae hpow]
  let a := fun l : Node N => {w | K₀ w = l ∧ I w = i}.indicator g
  have hset (l : Node N) : MeasurableSet {w | K₀ w = l ∧ I w = i} :=
    (measurableSet_eq_fun (hk.mono hp le_rfl) measurable_const).inter
      (measurableSet_eq_fun (hi.mono hp le_rfl) measurable_const)
  have h₁ : (z * P[f | past]) =ᵐ[P] fun w => ∑ l, a l w * B.K i l t k := by
    filter_upwards [he k] with w hw
    rw [Pi.mul_apply,show P[f | past] w = _ from hw,
      Finset.sum_eq_single_of_mem (K₀ w) (Finset.mem_univ _)]
    · by_cases h : I w = i <;> simp [a,z,h]
    · intro l _ h
      simp [a,h.symm]
  rw [integral_congr_ae h₁,integral_finsetSum _ (fun l _ =>
    (hu.integrable.indicator (hset l)).mul_const (B.K i l t k))]
  unfold markedFlow Coarse.evolve
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_mul_const,integral_indicator (hset l)]
  rfl

end LSV.ProductMeasure.Spread
