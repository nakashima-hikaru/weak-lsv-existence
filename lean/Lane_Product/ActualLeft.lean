module

public import Lane_Product.ActualCharge
public import Lane_Product.RawLimit
public import Lane_Rigidity.MarkConvergence

@[expose] public section

/-!
# §8 (pair), the first weak-star limit for the actual kernel.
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

include hb W hfp hN hn hlim hprice

theorem pair_left (hf : Continuous f) (hu : UnitRow f) :
    WeakStar (refFlux R) (fun j => kernelTest (row (G j)) f)
      (kernelTest (limitRow S (ν : Measure (SkorokhodD01 × Z)) Prod.snd
        (pathSpot Dyadic.time)) f) :=
  raw_weak_star (R:=R) hfp hN hn hlim (fun j => (Dyn j).paths)
    (fun j => (hb j).measurable) (fun j => (W j).know)
    (fun j => price_meas (W j)) hprice (fun _ _ => rfl)
    (fun j => ((W j).means (step_integrable S j (hb j)) (Dyn j).integrable_d).integrable_A)
    (fun j => (W j).rows) (fun j => (observed_charges Dyn S hb W hu j).1)
    (fullMark_unit S hu) (stepMark_unit S hu) (kernel_unit _ hu)
    (fun _ => kernel_unit _ hu) (mark_L1 S hf hu tendsto_id)
    (projected_limitRow (R:=R) S Dyadic.time_meas (price_map (R:=R) hlim) hu)

end LSV.ProductMeasure.Spread
