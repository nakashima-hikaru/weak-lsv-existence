/-
The §8 grid hypotheses from the finite-atom observation and actual
§7 dynamics. All inputs except convergence of the first moments
are obtained from the prelimit construction. The moment convergence
will be supplied separately by (pair).
-/
module

public import Lane_Rigidity.BlockMean
public import Lane_Rigidity.RetainedSteps

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology unitInterval BoundedContinuousFunction

namespace LSV.GridKernel
open Young BernsteinGrid RigidityGrid RateControl RateApprox GridStop

section Single

variable {κ ι : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {N : ℕ} {R : Reference} {G : Blocks R N κ ι}
  {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
  {v d : E × ℝ → ℝ} (W : Observed G P v d)

omit [MeasurableSingletonClass κ] [MeasurableSingletonClass ι] [IsProbabilityMeasure P] in
theorem price_meas : Measurable W.price :=
  (measurable_of_countable (fun k : Node N => site N k)).comp W.know

omit [MeasurableSingletonClass ι] [IsProbabilityMeasure P] in
theorem mean_ae (hN : 0 < N) :
    W.m =ᵐ[P.prod dt₁] atState W.price (rowMean G) := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae G.simultaneous] with w hw
  exact (rowMean_site G hN hw.1 (W.node w)).symm

theorem observed_means (hN : 0 < N)
    (hv : Integrable v (P.prod dt₁)) (hd : Integrable d (P.prod dt₁)) :
    Means (P.prod dt₁) v d W.A (atState W.price (rowMean G)) :=
  change_mean (W.means hv hd) (atState_meas (price_meas W) (rowMean_meas G)) (mean_ae W hN)

end Single

variable {Z : Type*} [MeasurableSpace Z] {qZ : Measure Z} [IsFiniteMeasure qZ]
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    {p : (j : ℕ) → Measure (Ω j)} [∀ j, IsProbabilityMeasure (p j)]
    {ℱ : (j : ℕ) → Filtration I (inferInstance : MeasurableSpace (Ω j))}
    {X : (j : ℕ) → Ω j → SkorokhodD01}
    {B : (j : ℕ) → Ω j → Z}
    {κ ι : ℕ → Type*} [∀ j, Fintype (κ j)] [∀ j, MeasurableSpace (κ j)]
    [∀ j, MeasurableSingletonClass (κ j)] [∀ j, Fintype (ι j)]
    [∀ j, MeasurableSpace (ι j)] [∀ j, MeasurableSingletonClass (ι j)]
    {R : Reference} {n : ℕ → ℕ} {G : ∀ j, Blocks R (n j) (κ j) (ι j)} {g : ST → ℝ}

def observedGrid (Dyn : ∀ j, Dynamics (p j) (ℱ j) (X j)) (S : Steps qZ)
    (hb : ∀ j, MeasurePreserving (B j) (p j) qZ)
    (W : ∀ j, Observed (G j) (p j) (stepAt S j (B j)) (Function.uncurry (Dyn j).d))
    (hfp : WeakFP 1 R.q R.L) (hN : ∀ j, 0 < n j) (hn : Tendsto n atTop atTop)
    (hl : TendstoInMeasure (refFlux R) (fun j => rowMean (G j)) atTop g) :
    Grid R S p B (fun j => (W j).price) (fun j => Function.uncurry (Dyn j).d) g :=
  gridOfDynamics Dyn hfp hN hn hb (fun j => (W j).rows) (fun j => price_meas (W j))
    (fun j => rowMean_meas (G j)) (fun j => rowMean_cellwise (G j) (hN j))
    (fun j => observed_means (W j) (hN j) (step_integrable S j (hb j)) (Dyn j).integrable_d) hl

end LSV.GridKernel
