module

public import Lane_Flux.ChainFine
public import Lane_Flux.RetainedPair

@[expose] public section

/-!
# §§6–8. Existence from the delayed chains

The assumptions below concern only observations and conditional moments
on the individual grids. Neither a limiting joint law nor a limiting
kernel, a mean-convergence assertion, or a square test is postulated.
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

variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
    {C : Encoding N M} {ν : Joint d r} {f : Feed C} {hT : D.T = 1}
    {κ : ℕ → Type*} [∀ j, Fintype (κ j)] [∀ j, MeasurableSpace (κ j)]
    [∀ j, MeasurableSingletonClass (κ j)]
    {G : ∀ j, LSV.RateControl.Grid (unitReference M hT) j (κ j)}
    {b : (j : ℕ) → Ω j → Trail d r}
    {φ : ℕ → ℕ} {π : Kernel ST V} [IsMarkovKernel π]

theorem nonempty_of_chains (h : A1 M N)
    (A : ∀ j, Chain (G j) (p j) (ℱ j) (X j) f.v (b j))
    (hb : ∀ j, MeasurePreserving (b j) (p j) (C.Q : Measure (Trail d r)))
    (hg : ChainHistory C p X b) (hpast : ChainPast A)
    (hc : ChainCuts ℱ b) (he : ChainFine A) :
    Nonempty (Coupling M N) := by
  obtain ⟨ν,φ,π,hφ,hπ,L,J,H⟩ := chains_extract (f:=f) (G:=G) A hb hg hpast
  exact nonempty_of_chain_packets (f:=f) (G:=G) h A hb hφ H L J
    (chain_packets (f:=f) A hc he hφ)

end LSV.BernsteinGrid
