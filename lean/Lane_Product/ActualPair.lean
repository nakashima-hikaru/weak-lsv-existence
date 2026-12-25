module

public import Lane_Product.ActualProduct
public import Lane_Rigidity.ObservedRight

@[expose] public section

/-!
# §8 (pair), simultaneous extraction from observed blocks.

This does not take any limit of the conditional rows as a hypothesis.
The input is a converging subsequence of joint paths with frozen base,
the finite-grid conditional transition identity, and the reference
weak equation. The second extraction is shared by all test functions.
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

include hb W hfp hN hn hlim hprice hpast

theorem extract_pair :
    ∃ (φ : ℕ → ℕ) (π : Kernel ST V), StrictMono φ ∧ IsMarkovKernel π ∧
      Pair (fun j => G (φ j)) (limitRow S (ν : Measure (SkorokhodD01 × Z)) Prod.snd (pathSpot Dyadic.time)) π := by
  have hp j : 0 < n j := lt_of_lt_of_le (by decide) (hN j)
  obtain ⟨φ,π,hφ,hπ,hR⟩ := observed_right Dyn S hb W hfp hp hn
  refine ⟨φ,π,hφ,hπ,?_⟩
  have ht := hφ.tendsto_atTop
  have hL : ContinuousLimit (fun t => R.q t) Q₀
      (fun j => jointLaw (P (φ j)) (X (φ j)) (Y (φ j))) ν :=
    ⟨hlim.weak.comp ht,fun j => hlim.fixed _,hlim.base,hlim.paths,hlim.marginals⟩
  exact observed_pair (G:=fun j => G (φ j)) (Y:=fun j => Y (φ j))
    (P:=fun j => P (φ j)) (X:=fun j => X (φ j))
    (ℱ:=fun j => ℱ (φ j)) (fun j => Dyn (φ j)) (retainedSteps S ht)
    (fun j => hb (φ j)) (fun j => W (φ j)) hfp (fun j => hN (φ j)) (hn.comp ht) hL
    (fun j => hprice (φ j)) (fun m i => ht.eventually (hpast m i)) hR

end LSV.ProductMeasure.Spread
