module

public import Lane_Product.ActualCharge
public import Lane_Product.ObservedTransitions
public import Lane_Rigidity.MarkConvergence
public import Lane_RateUI.Dyadic

@[expose] public section

/-!
# §8. Test the original lagged marks at each fixed dyadic resolution.
The fine sequence may already be a subsequence, without changing
any of the coarse intervals. Level zero has the constant label 1.
-/
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal unitInterval BoundedContinuousFunction
namespace LSV.ProductMeasure.Spread
open BernsteinGrid RateControl GridStop RigidityGrid GridKernel Young

variable {Z : Type*} [MeasurableSpace Z] {Q : Measure Z} [IsFiniteMeasure Q]
  {f : V → ℝ} {v : Z → ℝ → ℝ}

def lagValue (v : Z → ℝ → ℝ) : ℕ → ℕ → Z → ℝ
  | 0 => fun _ _ => 1
  | m+1 => fun i z => Dyadic.label m (v z) i

def lagTest (v : Z → ℝ → ℝ) (f : V → ℝ) : ℕ → ℝ × Z → ℝ
  | 0 => fun _ => f (positive 1)
  | m+1 => fun x => f (positive (Dyadic.approximate m (v x.2) x.1))

theorem lagValue_meas (hv : Measurable (Function.uncurry v)) (m i : ℕ) :
    Measurable (lagValue v m i) := by
  cases m with
  | zero => exact measurable_const
  | succ m => exact Dyadic.label_meas hv m i

theorem lagTest_unit (hv : Measurable (Function.uncurry v)) (hf : UnitRow f) (m : ℕ) :
    UnitRow (lagTest v f m) := by
  cases m with
  | zero => exact hf.comp (measurable_const (a:=positive 1))
  | succ m => exact hf.comp (positive_meas.comp ((Dyadic.approximate_meas hv m).comp measurable_swap))

omit [MeasurableSpace Z] in
theorem lagTest_at (v : Z → ℝ → ℝ) (f : V → ℝ) (m : ℕ) (i : Fin (2^m))
    (t : ℝ) (ht : t ∈ openCell 1 m i) (z : Z) :
    lagTest v f m (t,z) = f (positive (lagValue v m i z)) := by
  cases m with
  | zero => rfl
  | succ m =>
    exact congrArg (f ∘ positive) (Dyadic.at_cell i.isLt (Ioo_subset_Ioc_self ht) (v z))

theorem lagTest_limit (S : Steps Q) (hc : Continuous f) (hf : UnitRow f) :
    Tendsto (fun m => ∫ x, |lagTest S.v f m x - fullMark S f x| ∂onTime 1 Q)
      atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact mark_L1 (Dyadic.steps S.v S.measurable_v S.positive_v S.target_int)
    hc hf tendsto_id

variable {κ : Type*} {ι : Type} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {N : ℕ} {R : RateControl.Reference} {G : Blocks R N κ ι}
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {u d : Ω × ℝ → ℝ} {H : Observed G P u d} {A : Set ℝ}

omit [MeasurableSingletonClass κ] [MeasurableSingletonClass ι] [IsProbabilityMeasure P] in
theorem TransitionPieces.map {g : Ω → ℝ} (h : TransitionPieces H A g)
    {a : ℝ → ℝ} (ha : Measurable a) : TransitionPieces H A (a ∘ g) := by
  obtain ⟨b,m,hb,hm,h⟩ := h
  refine ⟨b,m,hb,hm,?_⟩
  intro i hi s t hs hst hl hu
  obtain ⟨l,K₀,I₀,past,h₁,h₂,h₃,hle,hK,hI,hg,h₄,h₅⟩ := h i hi s t hs hst hl hu
  exact ⟨l,K₀,I₀,past,h₁,h₂,h₃,hle,hK,hI,ha.comp hg,h₄,h₅⟩

end LSV.ProductMeasure.Spread
