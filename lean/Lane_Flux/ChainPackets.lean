module

public import Lane_Flux.ChainReading
public import Lane_Identification.GridToSquare

@[expose] public section

/-!
# §8. Close the main theorem from the delayed chain, paired tests, and packets

Here the exponentiated-price martingale assertion, prescribed input law,
and conditional G-rows are among the outputs, not separate limit hypotheses.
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

def ChainPackets (A : ∀ j, Chain (G j) (p j) (ℱ j) (X j) f.v (b j))
    (φ : ℕ → ℕ) : Prop :=
  GridPackets (fun j ↦ p (φ j)) (gridSlice X b φ) (retainedRates A φ)
    (factorRead r) (driverRead d D.ρ) (fun j ↦ degree (φ j))

theorem chain_tests
    (A : ∀ j, Chain (G j) (p j) (ℱ j) (X j) f.v (b j))
    (hb : ∀ j, MeasurePreserving (b j) (p j) (C.Q : Measure (Trail d r)))
    (hφ : StrictMono φ) (H : Pair (fun j ↦ G (φ j)) (realizedRow f ν) π)
    (L : MarketLimit M C (gridLaws p X b φ) ν) (J : Limit C ν)
    (ha : ChainPackets A φ) :
    RealizedTests f ν 1 := by
  have hc : ∀ᵐ w ∂(ν : Measure (Sample d r)), Continuous w.1 := (ContinuousLimit.paths L).mono fun _ h ↦ h.1
  have hs := gridToSquare
    (L:=basis ν) (f:=realizedRate f ν) (J:=sample ν) (Jj:=gridSlice X b φ)
    (ν:=ν) (νj:=gridLaws p X b φ) (Γ:=fun j ↦ Ω (φ j)) (μ:=fun j ↦ p (φ j))
    (S:=retainedSteps f.sequence hφ.tendsto_atTop) (R:=unitReference M hT)
    (d:=terminalRead hT f ν) (D:=retainedRates A φ) (g:=terminalDenom hT f ν)
    (y:=factorRead (d:=d) r) (W:=driverRead d D.ρ)
    (chainReading A hb hφ H) (retained_terminal (G:=G) L J hφ H)
    (factorRead_cont d r) (driverRead_cont d D.ρ) L.weak hc
    (sample_preserving ν) (gridSlice_preserving A hb φ) ha (terminal_reading_ae f J hT)
  intro t ht
  rw [hT] at ht
  exact hs t ht

theorem nonempty_of_chain_packets (h : A1 M N)
    (A : ∀ j, Chain (G j) (p j) (ℱ j) (X j) f.v (b j))
    (hb : ∀ j, MeasurePreserving (b j) (p j) (C.Q : Measure (Trail d r)))
    (hφ : StrictMono φ) (H : Pair (fun j ↦ G (φ j)) (realizedRow f ν) π)
    (L : MarketLimit M C (gridLaws p X b φ) ν) (J : Limit C ν)
    (ha : ChainPackets A φ) :
    Nonempty (Coupling M N) :=
  nonempty_of_realized_square (G:=fun j ↦ G (φ j)) (f:=f) h L J H zero_le_one (chain_tests A hb hφ H L J ha)

end LSV.BernsteinGrid
