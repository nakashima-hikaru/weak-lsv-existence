/-
§8 at the sampled block times: an explicit statement from (pair)
to the simultaneous continuous drift and square-root tests. The
actual split rows are used, so moment finiteness, the mesh term,
the support bound and UI are conclusions of the underlying lemmas.
-/
module

public import Lane_Rigidity.ObservedPairLimits
public import Lane_Rigidity.SqrtApprox

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology unitInterval BoundedContinuousFunction

namespace LSV.GridKernel
open Young BernsteinGrid RigidityGrid RateControl RateApprox GridStop

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {qZ : Measure Z} [IsFiniteMeasure qZ]
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    {p : (j : ℕ) → Measure (Ω j)} [∀ j, IsProbabilityMeasure (p j)]
    {ℱ : (j : ℕ) → Filtration I (inferInstance : MeasurableSpace (Ω j))}
    {X : (j : ℕ) → Ω j → SkorokhodD01}
    {B : (j : ℕ) → Ω j → Z}
    {κ ι : ℕ → Type*} [∀ j, Fintype (κ j)] [∀ j, MeasurableSpace (κ j)]
    [∀ j, MeasurableSingletonClass (κ j)] [∀ j, Fintype (ι j)]
    [∀ j, MeasurableSpace (ι j)] [∀ j, MeasurableSingletonClass (ι j)]
    {R : Reference} {n : ℕ → ℕ} {G : ∀ j, Blocks R (n j) (κ j) (ι j)} {π : Kernel ST V} [IsMarkovKernel π]
    {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
    {b : E → Z} {U : E × ℝ → ℝ}
    (Dyn : ∀ j, Dynamics (p j) (ℱ j) (X j)) (S : Steps qZ)
    (hb : ∀ j, MeasurePreserving (B j) (p j) qZ)
    (W : ∀ j, Observed (G j) (p j) (stepAt S j (B j)) (Function.uncurry (Dyn j).d))
    (hfp : WeakFP 1 R.q R.L) (hN : ∀ j, 0 < n j) (hn : Tendsto n atTop atTop)
    (h : Pair G (limitRow S P b U) π)
    (hb' : MeasurePreserving b P qZ) (hU : Measurable U)
    (hP : (P.prod dt₁).map (fun w => (w.2,U w)) = R.law)

include hb hfp hN hn h hb' hU hP

/-- With the same law on Z and exact prelimit node observations,
(variance) and both continuous approximations use one test. -/
theorem observed_rates {e : ℝ} (he : 0 < e) :
    ∃ ℓ : (ℝ × ℝ × Z) →ᵇ ℝ, (∀ x, 0 ≤ ℓ x) ∧
      ∀ᶠ j in atTop,
        lossAt (p j) (Function.uncurry (Dyn j).d) (W j).price (B j) ℓ +
          lossAt P (limitDrift R S P b U) U b ℓ ≤ e ∧
        gridVar p (fun k => Function.uncurry (Dyn k).d) (fun k => (W k).price) B ℓ n j +
          finalVar P (limitDrift R S P b U) U b ℓ ≤ e ∧
        gridRoot p (fun k => Function.uncurry (Dyn k).d) (fun k => (W k).price) B ℓ n j +
          finalRoot P (limitDrift R S P b U) U b ℓ ≤ e :=
  rate_approx (observedGrid Dyn S hb W hfp hN hn h.identify.2.1) (h.terminal hb' hU hP) he

theorem observed_sqrtApprox (a : ℕ) (ha : 0 < a) :
    ∃ ℓ : (ℝ × ℝ × Z) →ᵇ ℝ, (∀ x, 0 ≤ ℓ x) ∧
      limsup (fun j => ∫ w, |(Dyn j).d w.1 w.2 -
        ℓ (w.2,(W j).price w,B j w.1)| ∂(p j).prod dt₁) atTop +
        (∫ w, |limitDrift R S P b U w - ℓ (w.2,U w,b w.1)| ∂P.prod dt₁) ≤ 1 / (a:ℝ) ∧
      limsup (fun j => ∫ w, |Real.sqrt ((1-(W j).price w+(n j:ℝ)⁻¹)*(Dyn j).d w.1 w.2) -
        Real.sqrt (max (1-(W j).price w) 0 * ℓ (w.2,(W j).price w,B j w.1))|^2
          ∂(p j).prod dt₁) atTop +
      (∫ w, |Real.sqrt ((1-U w)*limitDrift R S P b U w) -
        Real.sqrt (max (1-U w) 0 * ℓ (w.2,U w,b w.1))|^2 ∂P.prod dt₁) ≤ 1 / (a:ℝ) :=
  sqrtApprox (observedGrid Dyn S hb W hfp hN hn h.identify.2.1) (h.terminal hb' hU hP) a ha

end LSV.GridKernel
