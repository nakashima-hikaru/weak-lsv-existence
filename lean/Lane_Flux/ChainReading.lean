module

public import Lane_Flux.RereadGrid

@[expose] public section

/-!
# §8. Derive the full prelimit rate interface along the retained indices

The degree, the factor approximations, and the conditional means have to
be retained along the *same* map. This does not change the terminal label.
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

abbrev gridSlice (X : (j : ℕ) → Ω j → SkorokhodD01)
    (b : (j : ℕ) → Ω j → Trail d r) (φ : ℕ → ℕ) (j : ℕ) :=
  gridSample (X (φ j)) (b (φ j))

abbrev retainedRates (A : ∀ j, Chain (G j) (p j) (ℱ j) (X j) f.v (b j))
    (φ : ℕ → ℕ) (j : ℕ) := Function.uncurry (A (φ j)).dyn.d

def chainReading (A : ∀ j, Chain (G j) (p j) (ℱ j) (X j) f.v (b j))
    (hb : ∀ j, MeasurePreserving (b j) (p j) (C.Q : Measure (Trail d r)))
    (hφ : StrictMono φ) (H : Pair (fun j ↦ G (φ j)) (realizedRow f ν) π) :
    LSV.RateApprox.Grid (unitReference M hT) (retainedSteps f.sequence hφ.tendsto_atTop)
      (fun j ↦ p (φ j)) (fun j ↦ baseRead (gridSlice X b φ j))
      (fun j ↦ stateRead (gridSlice X b φ j)) (retainedRates A φ) (terminalDenom hT f ν) :=
  rereadGrid
    (observedGrid (G:=fun j ↦ G (φ j)) (fun j ↦ (A (φ j)).dyn)
      (retainedSteps f.sequence hφ.tendsto_atTop) (fun j ↦ hb (φ j))
      (fun j ↦ (A (φ j)).observed f.known f.pos f.finite)
      (unitReference_fp M hT) (fun j ↦ degree_pos (φ j))
      (degree_tendsto.comp hφ.tendsto_atTop) H.identify.2.1)
    (fun j ↦ read_grid_meas (A (φ j)).path (b (φ j)))
    (fun j ↦ read_grid_eq (f:=f) (A (φ j)))

lemma chainReading_degree (A : ∀ j, Chain (G j) (p j) (ℱ j) (X j) f.v (b j))
    (hb : ∀ j, MeasurePreserving (b j) (p j) (C.Q : Measure (Trail d r)))
    (hφ : StrictMono φ) (H : Pair (fun j ↦ G (φ j)) (realizedRow f ν) π) :
    (chainReading A hb hφ H).n = fun j ↦ degree (φ j) := rfl

lemma retainTerminalSteps {Z E : Type*} [MeasurableSpace Z] [MeasurableSpace E]
    {Q : Measure Z} {F : Steps Q} {R : Reference} {P : Measure E}
    {B : E → Z} {U D : E × ℝ → ℝ} {g : ST → ℝ}
    (h : Terminal R F P B U D g) (ht : Tendsto φ atTop atTop) :
    Terminal R (retainedSteps F ht) P B U D g :=
  ⟨h.base,h.state,h.price,h.meas,h.drift⟩

theorem retained_terminal
    {Vj : ℕ → Joint d r} (L : MarketLimit M C Vj ν) (J : Limit C ν)
    (hφ : StrictMono φ) (H : Pair (fun j ↦ G (φ j)) (realizedRow f ν) π) :
    Terminal (unitReference M hT) (retainedSteps f.sequence hφ.tendsto_atTop) (basis ν).P
      (baseRead (sample ν)) (stateRead (sample ν)) (terminalRead hT f ν) (terminalDenom hT f ν) := by
  exact retainTerminalSteps (terminal_reading (κ:=fun j ↦ κ (φ j))
    (ι:=fun j ↦ Fin ((φ j+1)^2)) (n:=fun j ↦ degree (φ j))
    (G:=fun j ↦ G (φ j)) (hT:=hT) (f:=f) L J H) hφ.tendsto_atTop

abbrev gridLaws (p : (j : ℕ) → Measure (Ω j)) [∀ j, IsProbabilityMeasure (p j)]
    (X : (j : ℕ) → Ω j → SkorokhodD01) (b : (j : ℕ) → Ω j → Trail d r) (φ : ℕ → ℕ)
    (j : ℕ) : Joint d r := jointLaw (p (φ j)) (X (φ j)) (b (φ j))

omit [∀ j, MeasurableSingletonClass (κ j)] in
theorem gridSlice_preserving (A : ∀ j, Chain (G j) (p j) (ℱ j) (X j) f.v (b j))
    (hb : ∀ j, MeasurePreserving (b j) (p j) (C.Q : Measure (Trail d r)))
    (φ : ℕ → ℕ) (j : ℕ) :
    MeasurePreserving (gridSlice X b φ j) (p (φ j)) (gridLaws p X b φ j : Measure (Sample d r)) :=
  joint_preserving (A (φ j)).path (hb (φ j)).measurable

end LSV.BernsteinGrid
