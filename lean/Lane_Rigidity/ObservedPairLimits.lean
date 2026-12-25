/-
§8. Supply (pair) to the exact band rigidity theorem on the reference
flux measure. The degree and the finite state and label types may all
change along the sequence. No inverse-moment hypothesis appears here.
-/
module

public import Lane_Rigidity.ObservedGrid
public import Lane_Rigidity.TerminalRow

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology unitInterval BoundedContinuousFunction

namespace LSV.GridKernel
open Young BernsteinGrid RigidityGrid RateControl RateApprox GridStop

variable {κ ι : ℕ → Type*} [∀ j, Fintype (κ j)] [∀ j, MeasurableSpace (κ j)]
    [∀ j, MeasurableSingletonClass (κ j)] [∀ j, Fintype (ι j)]
    {R : Reference} {n : ℕ → ℕ} {G : ∀ j, Blocks R (n j) (κ j) (ι j)}
    {r π : Kernel ST V} [IsMarkovKernel r] [IsMarkovKernel π]

/-- The three all-tests limits, phrased for the actual cell kernels.
In particular this is *before* identifying π or the denominators. -/
structure Pair (G : ∀ j, Blocks R (n j) (κ j) (ι j)) (r π : Kernel ST V) : Prop where
  left : ∀ f : V → ℝ, Continuous f → (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
    WeakStar (refFlux R) (fun j => kernelTest (row (G j)) f) (kernelTest r f)
  right : ∀ f : V → ℝ, Continuous f → (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
    WeakStar (refFlux R) (fun j => kernelTest (biasKernel (row (G j))) f) (kernelTest π f)
  product : ∀ f : V → ℝ, Continuous f → (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
    ∀ ζ : ST → ℝ, Integrable ζ (refFlux R) → (∀ᵐ x ∂refFlux R, 0 ≤ ζ x) →
      limsup (fun j => ∫ x, ζ x * (kernelTest (row (G j)) f x *
        kernelTest (biasKernel (row (G j))) f x) ∂refFlux R) atTop ≤
        ∫ x, ζ x * (kernelTest r f x * kernelTest π f x) ∂refFlux R

theorem Pair.identify (h : Pair G r π) :
    (∀ᵐ x ∂R.law, 0 < active R x →
      (0 < firstMoment r x ∧ firstMoment r x < ⊤) ∧
      ∀ A : Set V, MeasurableSet A →
        π x A = (∫⁻ v in A, ENNReal.ofReal v.val ∂r x) / firstMoment r x) ∧
    TendstoInMeasure (refFlux R) (fun j => rowMean (G j)) atTop (meanVersion (active R) r) ∧
    (R.law ⊗ₘ r).withDensity (fun p => ENNReal.ofReal (rowRate (active R) r p)) =
      refFlux R ⊗ₘ π ∧
    Integrable (rowRate (active R) r) (R.law ⊗ₘ r) ∧
    (∫ p, rowRate (active R) r p ∂R.law ⊗ₘ r) = (refFlux R univ).toReal :=
  (meanlimit (μ := refFlux R) (q := R.law) (Rj := fun j => row (G j))
    (active_meas R) (active_nonneg R) rfl
    (fun j => Eventually.of_forall (moment_valid (G j))) h.left h.right h.product).2.2

variable {Z : Type*} [MeasurableSpace Z] {qZ : Measure Z}
    {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
    {b : E → Z} {U : E × ℝ → ℝ} {S : Steps qZ}

theorem Pair.terminal (h : Pair G (limitRow S P b U) π)
    (hb : MeasurePreserving b P qZ) (hU : Measurable U)
    (hP : (P.prod dt₁).map (fun w => (w.2,U w)) = R.law) :
    Terminal R S P b U (limitDrift R S P b U) (meanVersion (active R) (limitRow S P b U)) :=
  terminalOfRows hb hU (limitLabel_meas S hb.measurable) (limitLabel_value S hb)
    (limitRow_joint S hb.measurable hU hP) h.identify.2.2.1

theorem Pair.mass (h : Pair G (limitRow S P b U) π)
    (hb : MeasurePreserving b P qZ) (hU : Measurable U)
    (hP : (P.prod dt₁).map (fun w => (w.2,U w)) = R.law) :
    Integrable (limitDrift R S P b U) (P.prod dt₁) ∧
      (∫ w, limitDrift R S P b U w ∂P.prod dt₁) = (refFlux R univ).toReal :=
  rowRate_realization (active_meas R) (active_nonneg R) h.identify.2.2.1
    (measurable_snd.prodMk hU) (limitLabel_meas S hb.measurable)
    (limitRow_joint S hb.measurable hU hP)

end LSV.GridKernel
