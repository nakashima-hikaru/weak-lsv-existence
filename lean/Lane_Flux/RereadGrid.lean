module

public import Lane_Flux.GridReading

@[expose] public section

/-!
# §8. Retain the *actual* grid prices in the rate estimates

A chain's decoded cell is equal to its observed state almost everywhere,
not by pointwise definition. In particular the passage below preserves
the original degree and conditional mean sequence.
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

section Replace

variable {Z : Type*} [MeasurableSpace Z] {q : Measure Z} {R : Reference}
    {F : Steps q} {B : (j : ℕ) → Ω j → Z}
    {u u' d : (j : ℕ) → Ω j × ℝ → ℝ} {g : ST → ℝ}

def rereadGrid (A : LSV.RateApprox.Grid R F p B u d g)
    (hm : ∀ j, Measurable (u' j))
    (he : ∀ j, u j =ᵐ[(p j).prod dt₁] u' j) :
    LSV.RateApprox.Grid R F p B u' d g where
  n := A.n
  A := A.A
  m := A.m
  fp := A.fp
  pos := A.pos
  grows := A.grows
  base := A.base
  rows := by
    intro j
    filter_upwards [A.rows j,slices (he j)] with t ht he'
    intro v
    refine Eq.trans ?_ (ht v)
    apply integral_congr_ae
    filter_upwards [he'] with ω hω
    rw [hω]
  state := hm
  meas := A.meas
  cells := A.cells
  means := by
    intro j
    refine change_mean (A.means j) (atState_meas (hm j) (A.meas j)) ?_
    filter_upwards [he j] with w hw
    rw [atState,atState,hw]
  dmeas := A.dmeas
  dint := A.dint
  dnn := A.dnn
  ui := A.ui
  conv := A.conv

end Replace

section Price

variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D} {C : Encoding N M}
    {f : Feed C} {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {R : Reference} {n : ℕ}
    {G : LSV.RateControl.Grid R n κ} {E : Type*} [m : MeasurableSpace E]
    {P : Measure E} [IsProbabilityMeasure P] {L : Filtration I m}
    {u : E → SkorokhodD01} {b : E → Trail d r}

abbrev gridSample (u : E → SkorokhodD01) (b : E → Trail d r) (ω : E) : Sample d r :=
  (u ω,b ω)

lemma read_grid_meas (hu : Measurable u) (b : E → Trail d r) :
    Measurable (stateRead (gridSample u b)) :=
  joint_eval_measurable.comp ((hu.comp measurable_fst).prodMk
    (Dyadic.time_meas.comp measurable_snd))

lemma read_grid_eq (H : Chain G P L u f.v b) :
    (H.observed f.known f.pos f.finite).price =ᵐ[P.prod dt₁] stateRead (gridSample u b) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae H.sites] with w hw
  change site (degree n) (readSite (degree n) (u w.1 (Dyadic.time w.2))) = u w.1 (Dyadic.time w.2)
  exact decode_mem (c:=fun k : Node (degree n) => site (degree n) k) 0 (hw _)

end Price
end LSV.BernsteinGrid
