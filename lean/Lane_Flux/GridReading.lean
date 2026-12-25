module

public import Lane_Flux.RealizedAssembly
public import Lane_Identification.JointLimit

@[expose] public section

/-!
# §8. Terminal weights, continuous base coordinates, and time conventions

Pass from the canonical sample used for weak convergence to the completed
filtration underlying the joint driver. No stochastic-integral continuity
under convergence in law is invoked.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal Classical unitInterval
namespace LSV.BernsteinGrid

open LSV.Young LSV.GridKernel LSV.Coordinates LSV.Identification
open LSV.RigidityGrid LSV.RateControl LSV.GridStop LSV.RateApprox
open LSV.RateControl.Input

variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
    {C : Encoding N M} {ν : Joint d r} {f : Feed C} {Vj : ℕ → Joint d r}

def factorRead (r : ℕ) (s : ℝ) (z : Trail d r) : Vec d := (z (Dyadic.time s)).1

def driverRead (d : ℕ) (ρ : Vec r) (s : ℝ) (z : Trail d r) : ℝ :=
  linear ρ (blend ρ) (z (Dyadic.time s))

lemma factorRead_cont (d r : ℕ) (s : ℝ) : Continuous (factorRead (d:=d) r s) := by
  have h : Continuous (fun z : Trail d r ↦ z (Dyadic.time s)) :=
    continuous_id.eval continuous_const
  exact h.fst

lemma driverRead_cont (d : ℕ) (ρ : Vec r) (s : ℝ) : Continuous (driverRead d ρ s) :=
  (linear_cont ρ (blend ρ)).comp (continuous_id.eval continuous_const)

lemma factorRead_eq (ν : Joint d r) (s : ℝ) : factorRead r s ∘ baseRead (sample ν) = Y ν s :=
  rfl

lemma driverRead_eq (ρ : Vec r) (ν : Joint d r) (s : ℝ) :
    driverRead d ρ s ∘ baseRead (sample ν) = W ρ ν s := rfl

lemma stateRead_eq (ν : Joint d r) :
    stateRead (sample ν) = gridView (S:=basis ν) (price ν) := rfl

lemma joint_preserving {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → SkorokhodD01} {b : Ω → Trail d r}
    (hx : Measurable X) (hb : Measurable b) :
    MeasurePreserving (fun ω ↦ (X ω,b ω)) P (jointLaw P X b : Measure (Sample d r)) :=
  ⟨hx.prodMk hb,rfl⟩

lemma dyadic_unit_mem {t : ℝ} (ht : DyadicEnd 1 t) : t ∈ Ioc (0:ℝ) 1 := by
  obtain ⟨n,k,_,hk,hkn,rfl⟩ := ht
  exact ⟨mul_pos (Nat.cast_pos.mpr hk) (LSV.Lag.mesh_pos zero_lt_one n),
    (node_mem (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩) hkn).2⟩

theorem realized_tests_unit (hT : D.T = 1) {K : ℝ}
    (ht : ∀ t : ℝ, 0 < t → t ≤ 1 → DyadicEnd 1 t →
      SquareTests (basis ν) (W D.ρ ν) (state (price ν) (Y ν))
        (boundedSigma (realizedRate f ν)) t K
        (compensated (realizedRate f ν) (price ν) (Y ν) t)) :
    RealizedTests f ν K := by
  intro t h
  rw [hT] at h
  exact ht t (dyadic_unit_mem h).1 (dyadic_unit_mem h).2 h

variable {hT : D.T = 1} {κ ι : ℕ → Type*}
    [∀ j, Fintype (κ j)] [∀ j, MeasurableSpace (κ j)]
    [∀ j, MeasurableSingletonClass (κ j)] [∀ j, Fintype (ι j)]
    {n : ℕ → ℕ} {G : ∀ j, Blocks (unitReference M hT) (n j) (κ j) (ι j)}
    {π : Kernel ST V} [IsMarkovKernel π]

abbrev terminalRead (hT : D.T = 1) (f : Feed C) (ν : Joint d r) :=
  limitDrift (unitReference M hT) f.sequence (basis ν).P (baseRead (sample ν))
    (stateRead (sample ν))

abbrev terminalDenom (hT : D.T = 1) (f : Feed C) (ν : Joint d r) :=
  meanVersion (active (unitReference M hT)) (realizedRow f ν)

theorem terminal_reading (L : MarketLimit M C Vj ν) (J : Limit C ν)
    (H : Pair G (realizedRow f ν) π) :
    Terminal (unitReference M hT) f.sequence (basis ν).P (baseRead (sample ν))
      (stateRead (sample ν)) (terminalRead hT f ν) (terminalDenom hT f ν) :=
  realized_terminal L J H

theorem terminal_reading_ae (f : Feed C) (J : Limit C ν) (hT : D.T = 1) :
    terminalRead hT f ν =ᵐ[(basis ν).P.prod dt₁]
      fun w ↦ realizedRate f ν (w.2, stateRead (sample ν) w,
        factorRead r w.2 (baseRead (sample ν) w.1)) :=
  realized_rate f J hT

end LSV.BernsteinGrid
