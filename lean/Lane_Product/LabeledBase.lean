module

public import Lane_Product.RealObservation
public import Lane_Product.CellTransfer

@[expose] public section

/-!
# §8. Convergence of real-time tests with the changing mark.

The original joint probability space, not just the terminal occupation,
is used on the fine-grid side.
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
  {fj : ℕ → ℝ × Z → ℝ} {f : ℝ × Z → ℝ}

def testPath (ν : ProbabilityMeasure (SkorokhodD01 × Z))
    (g : ST →ᵇ ℝ) (f : ℝ × Z → ℝ) :=
  ∫ w, g (timePrice Dyadic.time w) * f (timeBase w) ∂jointTime 1 ν

def priceTest (g : ST →ᵇ ℝ) : (ℝ × ℝ × Z) →ᵇ ℝ :=
  g.compContinuous ⟨fun x => (x.2.1,x.1),continuous_snd.fst.prodMk continuous_fst⟩

theorem testPath_eq (ν : ProbabilityMeasure (SkorokhodD01 × Z)) (g : ST →ᵇ ℝ)
    (hf : Measurable f) :
    FixedBase.test (observeTime ν) (priceTest g) Prod.snd f = testPath ν g f :=
  integral_map realEval_meas.aemeasurable
    (((priceTest g).continuous.measurable.mul (hf.comp measurable_snd)).aestronglyMeasurable)

theorem testPath_limit (h : ContinuousLimit (fun t => R.q t) Q₀ μ ν)
    (hf : UnitRow f) (hfj : ∀ j, UnitRow (fj j))
    (hL : Tendsto (fun j => ∫ x, |fj j x - f x| ∂onTime 1 (Q₀ : Measure Z))
      atTop (𝓝 0)) (g : ST →ᵇ ℝ) :
    Tendsto (fun j => testPath (μ j) g (fj j)) atTop (𝓝 (testPath ν g f)) := by
  have hL' : Tendsto (fun j => ∫ x, ‖fj j x - f x‖ ∂(dtProb.prod Q₀ : Measure (ℝ × Z)))
      atTop (𝓝 0) := by simpa only [Real.norm_eq_abs] using! hL
  have hc := FixedBase.moving_test_limit (Q := dtProb.prod Q₀)
    (p := Prod.snd) (observe_limit h) continuous_snd
    (fun j => by rw [second_base,h.fixed]) (by rw [second_base,h.base])
    (priceTest g) (fun j => (hfj j).integrable) hf.integrable hL'
  simp only [fun j => testPath_eq (μ j) g (hfj j).measurable,
    testPath_eq ν g hf.measurable] at hc
  exact hc

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem testPath_fine {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → SkorokhodD01} {Y : Ω → Z}
    {U : ℝ × Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hU : Measurable U)
    (hp : ∀ t : I, ∀ᵐ w ∂P, X w t = U (t,w)) (g : ST →ᵇ ℝ) (hf : Measurable f) :
    testPath (jointLaw P X Y) g f =
      ∫ w, g (w.1,U w) * mark Y f w ∂onTime 1 P := by
  let F : Ω → SkorokhodD01 × Z := fun w => (X w,Y w)
  have hF : MeasurePreserving F P (jointLaw P X Y : Measure (SkorokhodD01 × Z)) :=
    ⟨hX.prodMk hY,rfl⟩
  have hμ := (MeasurePreserving.id (timeVol 1)).prod hF
  have hg : Measurable (fun w : ℝ × SkorokhodD01 × Z => g (timePrice Dyadic.time w) * f (timeBase w)) :=
    (g.continuous.measurable.comp (timePrice_meas (Z:=Z) Dyadic.time_meas)).mul
    (hf.comp timeBase_meas)
  rw [testPath,jointTime,← hμ.map_eq,integral_map hμ.measurable.aemeasurable
    hg.aestronglyMeasurable]
  apply integral_congr_ae
  have aux : ∀ᵐ w ∂onTime 1 P, X w.2 (Dyadic.time w.1) = U w := by
    have he := (measurable_evalPath (Z:=Z) Dyadic.time_meas).comp
      (measurable_fst.prodMk (hF.measurable.comp measurable_snd))
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun he hU)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have he : (Dyadic.time t : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht))
    simpa only [he] using! hp (Dyadic.time t)
  filter_upwards [aux] with w hw
  change g (w.1, X w.2 (Dyadic.time w.1)) * f (w.1,Y w.2) = _
  rw [hw]
  rfl

end LSV.ProductMeasure.Spread
