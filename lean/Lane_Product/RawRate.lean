module

public import Lane_Product.ScalarWindow
public import Lane_Product.LabeledBase
public import Lane_Rigidity.ContinuousTests

@[expose] public section

/-!
# §8. Flux replacement at the limit and on its approximating grids.
-/
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal unitInterval BoundedContinuousFunction
namespace LSV.ProductMeasure.Spread
open BernsteinGrid RateControl GridStop RigidityGrid

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] {R : RateControl.Reference}
  {ν : ProbabilityMeasure (SkorokhodD01 × Z)}
  {Q₀ : ProbabilityMeasure Z} {f : ℝ × Z → ℝ} {r : ST → ℝ}

def testBC (k : Test) : ST →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨_,test_cont k⟩ (‖k‖ + ‖k‖) fun x y =>
    (Real.dist_eq _ _).le.trans ((abs_sub _ _).trans
      (add_le_add (test_bound k x.1 x.2) (test_bound k y.1 y.2)))

def rateError (R : RateControl.Reference) (k : Test) :=
  ∫ x, |active R x - testValue k x.1 x.2| ∂R.law

theorem loss_tendsto {n : ℕ → ℕ} (R : RateControl.Reference)
    (hn : ∀ j, 0 < n j) (hl : Tendsto n atTop atTop) (k : Test) :
    Tendsto (fun j => ∫ z, R.loss k (n j) z ∂R.law) atTop (𝓝 (rateError R k)) := by
  unfold rateError
  have he : (∫ x, |active R x - testValue k x.1 x.2| ∂R.law) =
      ∫ x, |x.2 * R.w x - testValue k x.1 x.2| ∂R.law := by
    apply integral_congr_ae
    filter_upwards [active_eq R] with x hx
    rw [hx]
  rw [he]
  exact R.loss_limit k hn hl

theorem productInput (hfp : WeakFP 1 R.q R.L) : Input 1 R.q R.hq R.w :=
  ⟨zero_le_one,R.support,R.meas,R.nn,R.int,hfp⟩

def meshError (R : RateControl.Reference) (N : ℕ) :=
  ∫ x, |gridH 1 R.L N x - drift 1 R.law R.w x|

theorem mesh_tendsto (hfp : WeakFP 1 R.q R.L) {n : ℕ → ℕ}
    (hn : ∀ j, 2 ≤ n j) (hl : Tendsto n atTop atTop) :
    Tendsto (fun j => meshError R (n j)) atTop (𝓝 0) :=
  ((productInput (R:=R) hfp).convergence hn hl).drift.limit

theorem mesh_difference (hfp : WeakFP 1 R.q R.L) {N : ℕ} (hN : 0 < N)
    {g : ST → ℝ} (hg : UnitTest g) (hr : UnitRow r) :
    |(∫ x, g x * r x ∂refFlux R) - ∫ x, g x * (gridH 1 R.L N x * r x)| ≤ meshError R N := by
  have hΛ : refFlux R = weighted volume (drift 1 R.law R.w) :=
    law_density (fluxdensities zero_le_one R.support R.meas R.nn R.int hfp)
  have hme : Measurable (drift 1 R.law R.w) :=
    ext_meas _ (gridDensity_meas _ _ R.meas hCoeff)
  have hi : Integrable (drift 1 R.law R.w) :=
    ext_int (gridDensity_int R.meas R.nn R.int hCoeff)
  have hn : ∀ x, 0 ≤ drift 1 R.law R.w x :=
    ext_nn _ (gridDensity_nn _ _ R.nn hCoeff_nonneg)
  have hgrid : Integrable (gridH 1 R.L N) :=
    ext_int (hGrid_int R.support R.meas R.nn R.int hN)
  rw [integral_flux hΛ hme (Eventually.of_forall hn),abs_sub_comm]
  simp only [mul_left_comm (drift 1 R.law R.w _) (g _) (r _)]
  exact unit_pair_difference hg hr hgrid hi

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem testPath_target (hf : UnitRow f) (hr : UnitRow r)
    (hp : Projected 1 Dyadic.time ν R.law f r)
    {g : ST →ᵇ ℝ} (hg : UnitTest (⇑g)) (k : Test) :
    |(∫ x, g x * r x ∂refFlux R) - testPath ν (g * testBC k) f| ≤ rateError R k := by
  have he := integral_flux (Λ := weighted R.law r) (μ := R.law) (H := r) rfl
    hr.measurable (Eventually.of_forall fun x => (hr.bound x).1) (⇑(g * testBC k))
  have hz := hf.comp (timeBase_meas (Z := Z))
  rw [hp,integral_map (timePrice_meas Dyadic.time_meas).aemeasurable
    (g * testBC k).continuous.aestronglyMeasurable,
    integral_flux (Λ := weighted (jointTime 1 ν) (f ∘ timeBase)) (μ := jointTime 1 ν)
      (H := f ∘ timeBase) rfl hz.measurable (Eventually.of_forall fun x => (hz.bound x).1)] at he
  have he' : testPath ν (g * testBC k) f =
      ∫ x, g x * (testBC k x * r x) ∂R.law := by
    simpa only [testPath,Function.comp_apply,mul_apply,mul_comm,
      mul_left_comm,mul_assoc] using he
  rw [he',integral_flux (Λ := refFlux R) (μ := R.law) (H := active R) rfl
    (active_meas R) (Eventually.of_forall (active_nonneg R))]
  simp only [mul_left_comm (active R _) (g _) (r _)]
  exact unit_pair_difference hg hr (active_int R) ((testBC k).integrable (μ := R.law))

end LSV.ProductMeasure.Spread
