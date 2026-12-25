module

public import Lane_Flux.ChainReading
public import Lane_Product.CoarseLag

@[expose] public section

/-!
# §7–8. One subsequence for the continuous path law and the two row limits

The second extraction retains the first joint weak limit. The completed
sample is used for the terminal row, by an exact joint occupation identity.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal Classical unitInterval
namespace LSV.BernsteinGrid

open LSV.Young LSV.GridKernel LSV.Coordinates LSV.Identification
open LSV.RigidityGrid LSV.RateControl LSV.GridStop LSV.RateApprox
open LSV.RateControl.Input

variable {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
  {p : (j : ℕ) → Measure (Ω j)} [∀ j, IsProbabilityMeasure (p j)]
  {ℱ : (j : ℕ) → Filtration I (inferInstance : MeasurableSpace (Ω j))}
  {X : (j : ℕ) → Ω j → SkorokhodD01}
open LSV.ProductMeasure LSV.ProductMeasure.Spread

variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
    {C : Encoding N M} {ν : Joint d r} {f : Feed C} {hT : D.T = 1}
    {κ : ℕ → Type*} [∀ j, Fintype (κ j)] [∀ j, MeasurableSpace (κ j)]
    [∀ j, MeasurableSingletonClass (κ j)]
    {G : ∀ j, LSV.RateControl.Grid (unitReference M hT) j (κ j)}
    {b : (j : ℕ) → Ω j → Trail d r}
    {φ : ℕ → ℕ} {π : Kernel ST V} [IsMarkovKernel π]

def ChainPast (A : ∀ j, Chain (G j) (p j) (ℱ j) (X j) f.v (b j)) : Prop :=
  ∀ m (i : Fin (2^m)), ∀ᶠ j in atTop,
    TransitionPieces ((A j).observed f.known f.pos f.finite) (openCell 1 m i)
      (lagValue f.v m i ∘ b j)

def ChainHistory (C : Encoding N M)
    (p : (j : ℕ) → Measure (Ω j)) [∀ j, IsProbabilityMeasure (p j)]
    (X : (j : ℕ) → Ω j → SkorokhodD01) (b : (j : ℕ) → Ω j → Trail d r) : Prop :=
  ∀ j, (hist d r).atGrid C.Q (jointLaw (p j) (X j) (b j)) j

lemma chain_degree_two (j : ℕ) : 2 ≤ degree j := by
  unfold degree
  exact (show 2 ≤ 2*(j+1) by omega).trans (Nat.lt_two_pow_self).le

end LSV.BernsteinGrid
