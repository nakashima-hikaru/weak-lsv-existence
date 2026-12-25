module

public import Lane_Flux.RealizedInput

@[expose] public section

/-!
# §8. All row hypotheses and the final coupling on the completed limit basis

Only the product estimate and the dyadic square test remain inputs below.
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

variable {hT : D.T = 1} {κ ι : ℕ → Type*}
    [∀ j, Fintype (κ j)] [∀ j, MeasurableSpace (κ j)]
    [∀ j, MeasurableSingletonClass (κ j)] [∀ j, Fintype (ι j)]
    {n : ℕ → ℕ} {G : ∀ j, Blocks (unitReference M hT) (n j) (κ j) (ι j)}
    {π : Kernel ST V} [IsMarkovKernel π]

theorem realized_terminal (L : MarketLimit M C Vj ν) (J : Limit C ν)
    (H : Pair G (realizedRow f ν) π) :
    Terminal (unitReference M hT) f.sequence (basis ν).P (basePath ν)
      (gridView (S:=basis ν) (price ν))
      (limitDrift (unitReference M hT) f.sequence (basis ν).P (basePath ν)
        (gridView (S:=basis ν) (price ν)))
      (meanVersion (active (unitReference M hT)) (realizedRow f ν)) :=
  H.terminal J.basePreserving (gridView_meas (L.paths hT)) (realized_grid L hT)

theorem realized_match (h : A1 M N) (L : MarketLimit M C Vj ν) (J : Limit C ν)
    (H : Pair G (realizedRow f ν) π) :
    let g := realizedRate f ν
    Measurable g ∧ Integrable (Function.uncurry (rate g (price ν) (Y ν)))
      ((dt D.T).prod (basis ν).P) ∧
    ∃ K, Splits M (basis ν) (inverse (S:=basis ν) (price ν)) (Y ν) K ∧
      ValidRows M K ∧ MatchClock D K (price ν) (Y ν) g := by
  obtain ⟨hg,hi,_,hc⟩ := assembly_pair (L.paths hT) (realized_paths J) (L.prices hT)
    (J.sameInput hT).marginal h f.measurable f.active J.basePreserving (realized_weight f ν) H
  exact ⟨hg,hi,hc⟩

def RealizedTests (f : Feed C) (ν : Joint d r) (K : ℝ) : Prop :=
  ∀ s, DyadicEnd D.T s →
    SquareTests (basis ν) (W D.ρ ν) (state (price ν) (Y ν))
      (boundedSigma (realizedRate f ν)) s K
      (compensated (realizedRate f ν) (price ν) (Y ν) s)

theorem nonempty_of_realized_square (h : A1 M N)
    (L : MarketLimit M C Vj ν) (J : Limit C ν)
    (H : Pair G (realizedRow f ν) π)
    {K : ℝ} (hK : 0 ≤ K) (ht : RealizedTests f ν K) :
    Nonempty (Coupling M N) :=
  nonempty_of_pair_square (L.paths hT) (realized_paths J) (J.sameInput hT) (J.noise hT)
    (L.prices hT) h f.measurable f.active J.basePreserving (realized_weight f ν) H hK ht

end LSV.BernsteinGrid
