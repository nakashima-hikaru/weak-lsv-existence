module

public import LSV.GridJointEval
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

@[expose] public section

/-!
# §7. Weak convergence of the time–coordinate–base occupation laws

We use the time probability measure as an independent first coordinate,
then apply the mapping theorem on the continuity set. Equivalently this
integrates the test against time before taking its path-law expectation.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace LSV.GridStop

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z]
  {μ : ℕ → ProbabilityMeasure (SkorokhodD01 × Z)}
  {ν : ProbabilityMeasure (SkorokhodD01 × Z)}

def observe (p : I × SkorokhodD01 × Z) : ℝ × I × Z :=
  (p.2.1 p.1, p.1, p.2.2)

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
lemma observable : Measurable (observe (Z := Z)) :=
  (joint_eval_measurable.comp (measurable_snd.fst.prodMk measurable_fst)).prodMk
    (measurable_fst.prodMk measurable_snd.snd)

def observed (L : ProbabilityMeasure I) (R : ProbabilityMeasure (SkorokhodD01 × Z)) :
    ProbabilityMeasure (ℝ × I × Z) :=
  (L.prod R).map observe

theorem occupation_tendsto (L : ProbabilityMeasure I)
    (hμ : Tendsto μ atTop (𝓝 ν))
    (hc : ∀ᵐ w ∂(ν : Measure (SkorokhodD01 × Z)), Continuous w.1) :
    Tendsto (fun n ↦ observed L (μ n)) atTop (𝓝 (observed L ν)) := by
  have hl : Tendsto (fun n ↦ L.prod (μ n)) atTop (𝓝 (L.prod ν)) :=
    (ProbabilityMeasure.continuous_prod.tendsto (L,ν)).comp
      (tendsto_const_nhds.prodMk_nhds hμ)
  refine ProbabilityMeasure.tendsto_map_seq_of_ae_tendsto hl
    (fun _ ↦ observable.aemeasurable) observable.aemeasurable ?_
  have ht : ∀ᵐ w ∂(L.prod ν : Measure (I × SkorokhodD01 × Z)), Continuous w.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae hc
  filter_upwards [ht] with w hw
  intro u hu
  exact (moving_eval hw.continuousAt hu.snd_nhds.fst_nhds hu.fst_nhds).prodMk_nhds
    (hu.fst_nhds.prodMk_nhds hu.snd_nhds.snd_nhds)

omit [BorelSpace Z] in
theorem observed_base (L : ProbabilityMeasure I) :
    (observed L ν).map Prod.snd = L.prod (ν.map Prod.snd) := by
  apply Subtype.ext
  change (((L : Measure I).prod (ν : Measure (SkorokhodD01 × Z))).map observe).map Prod.snd =
    (L : Measure I).prod ((ν : Measure (SkorokhodD01 × Z)).map Prod.snd)
  rw [Measure.map_map measurable_snd observable]
  rw [show (Prod.snd ∘ observe (Z := Z)) = Prod.map id Prod.snd by rfl]
  simpa only [Measure.map_id] using
    (Measure.map_prod_map (L : Measure I) (ν : Measure (SkorokhodD01 × Z))
      measurable_id measurable_snd).symm

end LSV.GridStop
