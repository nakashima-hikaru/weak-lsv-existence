module

public import Lane_Flux.SinglePacket
public import Lane_Flux.ChainPackets

@[expose] public section

/-!
# §8. Apply the actual one-step cross moments before extraction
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
open LSV.RateControl.Dyadic

variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
    {C : Encoding N M} {ν : Joint d r} {f : Feed C} {hT : D.T = 1}
    {κ : ℕ → Type*} [∀ j, Fintype (κ j)] [∀ j, MeasurableSpace (κ j)]
    [∀ j, MeasurableSingletonClass (κ j)]
    {G : ∀ j, LSV.RateControl.Grid (unitReference M hT) j (κ j)}
    {b : (j : ℕ) → Ω j → Trail d r}
    {φ : ℕ → ℕ} {π : Kernel ST V} [IsMarkovKernel π]

def ChainCuts (ℱ : (j : ℕ) → Filtration I (inferInstance : MeasurableSpace (Ω j)))
    (b : (j : ℕ) → Ω j → Trail d r) : Prop :=
  ∀ j, ∀ k ≤ 2^(j+1), Measurable[ℱ j (boundary j k)]
    ((hist d r).cut (boundary j k) ∘ b j)

def ChainFine (A : ∀ j, Chain (G j) (p j) (ℱ j) (X j) f.v (b j)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
    ∃ (Z ξ : ℕ → Ω j → ℝ) (cutoff : ℝ),
      cutoff ≤ δ^2 ∧
      (∀ᵐ ω ∂p j, ∀ i < 2^(j+1),
        Z i ω = dep D.ρ (boundary j (i+1)) (b j ω) - dep D.ρ (boundary j i) (b j ω)) ∧
      FineMoments (p j) (gridPast (ℱ j) (LSV.Lag.mesh_pos zero_lt_one (j+1)).le)
        (blockInc (A j).dyn.M (mesh₁ j)) Z ξ (Function.uncurry (A j).dyn.a)
        (mesh₁ j) (2^(j+1)) δ cutoff

theorem chain_packets (A : ∀ j, Chain (G j) (p j) (ℱ j) (X j) f.v (b j))
    (hc : ChainCuts ℱ b) (he : ChainFine A) (hφ : StrictMono φ) :
    ChainPackets A φ := by
  intro δ hδ m
  filter_upwards [hφ.tendsto_atTop.eventually (he δ hδ),
    hφ.tendsto_atTop.eventually (eventually_ge_atTop m)] with j hj hm
  obtain ⟨Z,ξ,c,hc',hz,hf⟩ := hj
  exact ⟨φ j+1,hm.trans (Nat.le_succ _),
    chain_packet (f:=f) (A (φ j)) (hc (φ j)) hc' hz hf⟩

end LSV.BernsteinGrid
