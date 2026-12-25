module

public import Lane_Product.ActualLeft
public import Lane_Product.CoarseLag
public import Lane_Product.ChargedComparison
public import Lane_Rigidity.ObservedPairLimits

@[expose] public section

/-!
# §8 (pair). From the Poisson block observations to all three tests.

Given the extracted biased kernel, the product upper bound and the
first weak-star limit follow. The only extra condition on coarse
marks is the conditional transition law, not a moment estimate or
a convergence property.
-/
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal unitInterval BoundedContinuousFunction
namespace LSV.ProductMeasure.Spread
open BernsteinGrid RateControl GridStop RigidityGrid GridKernel Young

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] {Q₀ : ProbabilityMeasure Z}
  {ν : ProbabilityMeasure (SkorokhodD01 × Z)} {f : V → ℝ}

variable {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
  {P : (j : ℕ) → Measure (Ω j)} [∀ j, IsProbabilityMeasure (P j)]
  {ℱ : (j : ℕ) → Filtration I (inferInstance : MeasurableSpace (Ω j))}
  {n : ℕ → ℕ} {X : (j : ℕ) → Ω j → SkorokhodD01} {Y : (j : ℕ) → Ω j → Z}
  {κ : ℕ → Type*} {ι : ℕ → Type} [∀ j, Fintype (κ j)] [∀ j, MeasurableSpace (κ j)]
  [∀ j, MeasurableSingletonClass (κ j)] [∀ j, Fintype (ι j)]
  [∀ j, MeasurableSpace (ι j)] [∀ j, MeasurableSingletonClass (ι j)]
  {R : RateControl.Reference} {G : ∀ j, Blocks R (n j) (κ j) (ι j)}
  (Dyn : ∀ j, GridStop.Dynamics (P j) (ℱ j) (X j)) (S : Steps (Q₀ : Measure Z))
  (hb : ∀ j, MeasurePreserving (Y j) (P j) (Q₀ : Measure Z))
  (W : ∀ j, Observed (G j) (P j) (stepAt S j (Y j)) (Function.uncurry (Dyn j).d))
  (hfp : WeakFP 1 R.q R.L) (hN : ∀ j, 2 ≤ n j) (hn : Tendsto n atTop atTop)
  (hlim : ContinuousLimit (fun t => R.q t) Q₀ (fun j => jointLaw (P j) (X j) (Y j)) ν)
  (hprice : ∀ j, ∀ t : I, ∀ᵐ w ∂P j, X j w t = (W j).price (w,t))
  (hpast : ∀ m (i : Fin (2^m)), ∀ᶠ j in atTop,
    TransitionPieces (W j) (openCell 1 m i) (lagValue S.v m i ∘ Y j))
  {π : Kernel ST V}
  (hright : ∀ f : V → ℝ, Continuous f → (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
    WeakStar (refFlux R) (fun j => kernelTest (biasKernel (row (G j))) f)
      (kernelTest π f))

include hb W hfp hN hn hlim hprice hpast hright

theorem observed_pair :
    Pair G (limitRow S (ν : Measure (SkorokhodD01 × Z)) Prod.snd (pathSpot Dyadic.time)) π := by
  refine ⟨fun f hc hu => pair_left Dyn S hb W hfp hN hn hlim hprice hc
    ⟨hc.measurable,hu⟩,hright,?_⟩
  intro f hc hbnd
  have hu : UnitRow f := ⟨hc.measurable,hbnd⟩
  have hco := lagTest_unit S.measurable_v hu
  have hz : ∀ m, ∀ i : Fin (2^m), UnitRow (fun z => f (positive (lagValue S.v m i z))) :=
    fun m i => hu.comp (positive_meas.comp (lagValue_meas S.measurable_v m i))
  have hY j := (hb j).measurable
  have hz' m j := mark_unit (hY j) (hco m)
  have hn' j : 0 < n j := lt_of_lt_of_le (by decide) (hN j)
  obtain ⟨ha,hd⟩ := charge_pair Dyn S hb W hn' hu hco
  have he := price_map (R:=R) hlim
  obtain ⟨rco,hrco⟩ := projected_sequence Dyadic.time_meas he hco
  have hinit := projected_limitRow (R:=R) S Dyadic.time_meas he hu
  refine (productInput (R:=R) hfp).product_limsup_charged hN hn hlim Dyadic.time_meas
    hz (lagTest_at S.v f)
    (fun _ => kernel_unit _ hu) (fun _ => kernel_unit _ hu) (kernel_unit _ hu)
    (fun m j => coarseR_unit (W j) (hz' m j)) (fun m j => coarseP_unit (W j) (hz' m j))
    (fun m => (hrco m).1) (hright f hc hbnd)
    (fun j => (W j).know.comp measurable_swap) hb ha hd
    (fullMark_unit S hu) (stepMark_unit S hu) hco
    (mark_L1 S hc hu tendsto_id) (lagTest_limit S hc hu) hinit (fun m => (hrco m).2) ?_
  intro m i
  filter_upwards [hpast m i] with j hj
  refine block_cover (W j) (Dyn j).paths (hY j) (hprice j) (hz m i) (hco m)
    (openCell_time zero_le_one m i) (lagTest_at S.v f m i) ?_
  exact marked_of_transition (W j) ((hz m i).comp (hY j))
    (fun b h w => lagTest_at S.v f m i b h (Y j w))
    (hj.map (hu.measurable.comp positive_meas))

end LSV.ProductMeasure.Spread
