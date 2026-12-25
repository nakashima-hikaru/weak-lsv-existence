module

public import Lane_RateUI.Reference
public import Lane_Product.SpreadComparison
public import Lane_RateUI.Left
public import LSV.BaseTestLimit

@[expose] public section

/-!
# §8. Real-time occupation and the retained exogenous marginal.

The test estimates use real time on (0,1], not a fresh draw from a
different time law. Only the evaluation of the right-continuous path
is composed with the projection to the unit interval.
-/
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal unitInterval BoundedContinuousFunction
namespace LSV.ProductMeasure.Spread
open BernsteinGrid RateControl GridStop

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] {R : RateControl.Reference}
  {μ : ℕ → ProbabilityMeasure (SkorokhodD01 × Z)}
  {ν : ProbabilityMeasure (SkorokhodD01 × Z)}
  {Q₀ : ProbabilityMeasure Z}

theorem price_map (h : ContinuousLimit (fun t => R.q t) Q₀ μ ν) :
    (jointTime 1 ν).map (timePrice Dyadic.time) = R.law := by
  have hm := timePrice_meas (Z:=Z) Dyadic.time_meas
  ext A hA
  rw [Measure.map_apply hm hA, jointTime,Measure.prod_apply (hm hA),
    RateControl.Reference.law,occ,Measure.compProd_apply hA]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  let u : I := ⟨t,Ioc_subset_Icc_self ht⟩
  have hm' : Measurable (fun w : SkorokhodD01 × Z => w.1 u) :=
    joint_eval_measurable.comp (measurable_fst.prodMk measurable_const)
  change _ = (R.q u.val : Measure ℝ) (Prod.mk t ⁻¹' A)
  have he : (R.q u.val : Measure ℝ) = (ν : Measure (SkorokhodD01 × Z)).map
      (fun w => w.1 u) := congrArg ProbabilityMeasure.toMeasure (h.marginals u).symm
  rw [he,Measure.map_apply hm' (measurable_prodMk_left hA)]
  have ht' : Dyadic.time t = u := Dyadic.time_coe u
  simp only [preimage_preimage,timePrice,evalPath,ht']

def dtProb : ProbabilityMeasure ℝ :=
  ⟨dt₁,⟨by rw [dt₁,Measure.restrict_apply_univ,Real.volume_Ioc]; simp⟩⟩

def realEval (x : ℝ × SkorokhodD01 × Z) :=
  (x.2.1 (Dyadic.time x.1),x.1,x.2.2)

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem realEval_meas : Measurable (realEval (Z:=Z)) :=
  (measurable_evalPath Dyadic.time_meas).prodMk timeBase_meas

def observeTime (ν : ProbabilityMeasure (SkorokhodD01 × Z)) :=
  (dtProb.prod ν).map realEval

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem second_base (ν : ProbabilityMeasure (SkorokhodD01 × Z)) :
    (observeTime ν).map Prod.snd = dtProb.prod (ν.map Prod.snd) := by
  apply Subtype.ext
  change (((dtProb : Measure ℝ).prod (ν : Measure (SkorokhodD01 × Z))).map realEval).map
    Prod.snd = (dtProb : Measure ℝ).prod ((ν : Measure (SkorokhodD01 × Z)).map Prod.snd)
  rw [Measure.map_map measurable_snd realEval_meas]
  rw [show (Prod.snd ∘ realEval (Z:=Z)) = Prod.map id Prod.snd by rfl]
  simpa only [Measure.map_id] using
    (Measure.map_prod_map (dtProb : Measure ℝ) (ν : Measure (SkorokhodD01 × Z))
      measurable_id measurable_snd).symm

theorem observe_limit (h : ContinuousLimit (fun t => R.q t) Q₀ μ ν) :
    Tendsto (fun n => observeTime (μ n)) atTop (𝓝 (observeTime ν)) := by
  have hl : Tendsto (fun n => dtProb.prod (μ n)) atTop (𝓝 (dtProb.prod ν)) :=
    (ProbabilityMeasure.continuous_prod.tendsto (dtProb,ν)).comp
      (tendsto_const_nhds.prodMk_nhds h.weak)
  refine ProbabilityMeasure.tendsto_map_seq_of_ae_tendsto hl
    (fun _ => realEval_meas.aemeasurable) realEval_meas.aemeasurable ?_
  have ht : ∀ᵐ w ∂(dtProb.prod ν : Measure (ℝ × SkorokhodD01 × Z)), Continuous w.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae (h.paths.mono fun _ hx => hx.1)
  filter_upwards [ht] with w hw
  intro u hu
  have ht' : Continuous Dyadic.time := continuous_projIcc
  exact (moving_eval hw.continuousAt hu.snd_nhds.fst_nhds
    ((ht'.tendsto w.1).comp hu.fst_nhds)).prodMk_nhds
    (hu.fst_nhds.prodMk_nhds hu.snd_nhds.snd_nhds)

end LSV.ProductMeasure.Spread
