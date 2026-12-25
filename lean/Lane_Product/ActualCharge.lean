module

public import Lane_Rigidity.TerminalRow
public import Lane_Product.ObservedKernel
public import Lane_Product.CoarseRows
public import Lane_Product.CellTransfer
public import Lane_RateUI.RateTails
public import Lane_Rigidity.ObservedGrid

@[expose] public section

/-!
# §8. Charge both rows with the actual §7 rates, including their tails.
-/
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal unitInterval BoundedContinuousFunction
namespace LSV.ProductMeasure.Spread
open BernsteinGrid RateControl GridStop RigidityGrid GridKernel Young

variable {Z : Type*} [MeasurableSpace Z] {Q : Measure Z} [IsFiniteMeasure Q]
  {f : V → ℝ}

def stepMark (S : Steps Q) (f : V → ℝ) (m : ℕ) (x : ℝ × Z) :=
  f (positive (S.step m x.2 x.1))

def fullMark (S : Steps Q) (f : V → ℝ) (x : ℝ × Z) :=
  f (positive (S.v x.2 x.1))

omit [IsFiniteMeasure Q] in
theorem stepMark_unit (S : Steps Q) (hf : UnitRow f) (m : ℕ) :
    UnitRow (stepMark S f m) :=
  hf.comp (positive_meas.comp ((S.measurable_step m).comp measurable_swap))

omit [IsFiniteMeasure Q] in
theorem fullMark_unit (S : Steps Q) (hf : UnitRow f) :
    UnitRow (fullMark S f) :=
  hf.comp (positive_meas.comp (S.measurable_v.comp measurable_swap))

theorem mark_unit {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → Z} (hY : Measurable Y)
    {w : ℝ × Z → ℝ} (hw : UnitRow w) : UnitRow (mark Y w) :=
  hw.comp (measurable_fst.prodMk (hY.comp measurable_snd))

variable {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
  {P : (j : ℕ) → Measure (Ω j)} [∀ j, IsProbabilityMeasure (P j)]
  {ℱ : (j : ℕ) → Filtration I (inferInstance : MeasurableSpace (Ω j))}
  {n : ℕ → ℕ} {X : (j : ℕ) → Ω j → SkorokhodD01} {Y : (j : ℕ) → Ω j → Z}
  {κ : ℕ → Type*} {ι : ℕ → Type} [∀ j, Fintype (κ j)] [∀ j, MeasurableSpace (κ j)]
  [∀ j, MeasurableSingletonClass (κ j)] [∀ j, Fintype (ι j)]
  [∀ j, MeasurableSpace (ι j)] [∀ j, MeasurableSingletonClass (ι j)]
  {R : RateControl.Reference} {G : ∀ j, Blocks R (n j) (κ j) (ι j)}
  (Dyn : ∀ j, GridStop.Dynamics (P j) (ℱ j) (X j)) (S : Steps Q)
  (hb : ∀ j, MeasurePreserving (Y j) (P j) Q)
  (W : ∀ j, Observed (G j) (P j) (stepAt S j (Y j)) (Function.uncurry (Dyn j).d))

include hb
omit [IsFiniteMeasure Q] in
theorem observed_charges (hf : UnitRow f) (j : ℕ) :
    Charged (P j) 1 R.L ((W j).node ∘ Prod.swap) ((W j).A ∘ Prod.swap)
      (mark (Y j) (stepMark S f j)) (kernelTest (row (G j)) f) ∧
    Charged (P j) 1 R.L ((W j).node ∘ Prod.swap) (Function.uncurry (Dyn j).d ∘ Prod.swap)
      (mark (Y j) (stepMark S f j)) (kernelTest (biasKernel (row (G j))) f) :=
  kernel_charges (W j) hf (positive_meas.comp ((step_meas S j (hb j)).comp measurable_swap))
    (Eventually.of_forall fun w => positive_value (step_pos S j _ w))

theorem charge_pair (hN : ∀ j, 0 < n j) (hf : UnitRow f)
    {c : ℕ → ℝ × Z → ℝ} (hc : ∀ m, UnitRow (c m)) :
    ChargedRows 1 R.L P (fun j => (W j).node ∘ Prod.swap) Y
      (fun j => (W j).A ∘ Prod.swap) (stepMark S f) c
      (fun j => kernelTest (row (G j)) f)
      (fun m j => coarseR (W j) (mark (Y j) (c m))) ∧
    ChargedRows 1 R.L P (fun j => (W j).node ∘ Prod.swap) Y
      (fun j => Function.uncurry (Dyn j).d ∘ Prod.swap) (stepMark S f) c
      (fun j => kernelTest (biasKernel (row (G j))) f)
      (fun m j => coarseP (W j) (mark (Y j) (c m))) := by
  have hm j := (W j).means (step_integrable S j (hb j)) (Dyn j).integrable_d
  have hA := active_tails R hN (fun j => (hm j).measurable_A)
    (fun j => (hm j).integrable_A) (fun j => (W j).rows)
  have hd := drift_tails Dyn (R.rates Dyn S hb hN (fun j => (W j).rows) hm).1
  have hpair m j := charged_of_observed (W j) (mark_unit (hb j).measurable (hc m))
    (coarse_slices (W j) (mark_unit (hb j).measurable (hc m)))
  have hrow := observed_charges Dyn S hb W hf
  refine ⟨⟨fun j => (hm j).integrable_A.swap,fun j => (hm j).measurable_A.comp measurable_swap,
    ?_,swap_tails hA,fun j => (hrow j).1,fun m => Eventually.of_forall fun j => (hpair m j).1⟩,
    ⟨fun j => (Dyn j).integrable_d.swap,fun j => (Dyn j).measurable_d.comp measurable_swap,
      fun j => Eventually.of_forall fun x => (Dyn j).nonnegative _ _,swap_tails hd,
      fun j => (hrow j).2,fun m => Eventually.of_forall fun j => (hpair m j).2⟩⟩
  intro j
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (G j).A0_nn] with w hw
  exact hw ((W j).node w.swap)

end LSV.ProductMeasure.Spread
