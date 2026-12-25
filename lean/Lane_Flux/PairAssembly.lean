module

public import Lane_Flux.GridView

@[expose] public section

/-!
# §8. From the product and square tests on grid laws to the actual coupling

There is no independence or moment assumption concerning the limiting
joint law. Its rows are obtained by conditioning the two observed labels.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal Classical
namespace LSV.BernsteinGrid

variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
  {γ : ℝ → ℝ} {S : Basis} {Y : Proc S (Vec d)} {U : Proc S ℝ}
open LSV.Young LSV.GridKernel LSV.Coordinates LSV.Identification
open LSV.RigidityGrid LSV.GridKernel LSV.RateControl LSV.GridStop LSV.RateApprox

variable {Z : Type*} [MeasurableSpace Z] {Q : Measure Z} {F : Steps Q} {b : S.Ω → Z}

variable {hT : D.T = 1} {κ ι : ℕ → Type*}
    [∀ j, Fintype (κ j)] [∀ j, MeasurableSpace (κ j)]
    [∀ j, MeasurableSingletonClass (κ j)] [∀ j, Fintype (ι j)]
    {n : ℕ → ℕ} {G : ∀ j, Blocks (unitReference M hT) (n j) (κ j) (ι j)}
    {π : Kernel ST V} [IsMarkovKernel π]

theorem pair_active {R : Kernel ST V} [IsMarkovKernel R] (h : Pair G R π) :
    ActiveLabel M R := by
  have hv := h.identify.1
  rw [unitReference_law,unitReference_active] at hv
  exact hv.mono fun z hz ha ↦ (hz ha).1

theorem assembly_pair (hu : Paths S D.T U (phi D.x₀))
    (hy : Paths S D.T Y D.y₀) (hq : ∀ t ∈ Icc 0 D.T, S.P.map (U t) = (M.μ t).map phi)
    (hη : ∀ t ∈ Icc 0 D.T, S.P.map (Y t) = N.η t)
    (h : A1 M N) (hγ : Measurable γ) (hp : ∀ t ∈ M.active, 0 < γ t)
    (hb : MeasurePreserving b S.P Q) (hf : LabelReads M γ Y F b)
    (hl : Pair G (limitRow F S.P b (gridView U)) π) :
    let g := terminalRate M γ (limitRow F S.P b (gridView U))
    Measurable g ∧ Integrable (Function.uncurry (rate g U Y)) ((dt D.T).prod S.P) ∧
    (limitDrift (unitReference M hT) F S.P b (gridView U) =ᵐ[S.P.prod dt₁]
      (fun w ↦ rate g U Y w.2 w.1)) ∧
    ∃ K, Splits M S (inverse U) Y K ∧ ValidRows M K ∧ MatchClock D K U Y g := by
  have hj := gridView_labels hT hu hy hq hγ hb.measurable hf
  obtain ⟨hg,hi,hc⟩ := assembly_clock hu hy hq hη h hγ hp hj (pair_active hl)
  exact ⟨hg,hi,gridView_rate hT U hb hf,hc⟩

theorem nonempty_of_pair_square {B : Proc S (Vec r)} {W : Proc S ℝ} {C : ℝ}
    (hu : Paths S D.T U (phi D.x₀)) (hy : Paths S D.T Y D.y₀)
    (hB : SameInputLaw N S Y B) (hw : IsJointBrownian S D.T D.ρ W B)
    (hq : ∀ t ∈ Icc 0 D.T, S.P.map (U t) = (M.μ t).map phi)
    (h : A1 M N) (hγ : Measurable γ) (hp : ∀ t ∈ M.active, 0 < γ t)
    (hb : MeasurePreserving b S.P Q) (hf : LabelReads M γ Y F b)
    (hl : Pair G (limitRow F S.P b (gridView U)) π) (hC : 0 ≤ C)
    (ht : let g := terminalRate M γ (limitRow F S.P b (gridView U))
          ∀ s, DyadicEnd D.T s → SquareTests S W (state U Y) (boundedSigma g) s C
            (compensated g U Y s)) :
    Nonempty (Coupling M N) := by
  have hj := gridView_labels hT hu hy hq hγ hb.measurable hf
  exact nonempty_of_label_square hu hy hB hw hq h hγ hp hj (pair_active hl) hC ht

end LSV.BernsteinGrid
