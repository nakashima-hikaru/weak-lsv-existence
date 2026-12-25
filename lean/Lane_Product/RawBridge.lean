module

public import Lane_Product.RawRate

@[expose] public section

/-!
# §8. Deterministic upper bound for the fine raw row.
The cost of averaging the test is evaluated *after* replacing the
unbounded reference rate. No boundedness of the actual rate is needed.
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

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : ℕ} {X : Ω → SkorokhodD01} {Y : Ω → Z}
  {K : Ω × ℝ → Node N} {A U : Ω × ℝ → ℝ}

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem raw_cost (hfp : WeakFP 1 R.q R.L)
    (hN : 0 < N) (hX : Measurable X) (hY : Measurable Y)
    (hK : Measurable K) (hU : Measurable U)
    (hp : ∀ t : I, ∀ᵐ w ∂P, X w t = U (w,t))
    (hs : ∀ w, U w = site N (K w).val)
    (hA : Integrable A (P.prod dt₁)) (hb : R.Rows P N U A)
    (hc : Charged P 1 R.L (K ∘ Prod.swap) (A ∘ Prod.swap) (mark Y f) r)
    (hf : UnitRow f) (hr : UnitRow r)
    {g : ST →ᵇ ℝ} (hg : UnitTest (⇑g)) (k : Test) {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ t ∈ Icc (0:ℝ) 1, ∀ i : Node N, |avg g t i - g (t,site N i.val)| ≤ δ) :
    |(∫ x, g x * r x ∂refFlux R) - testPath (jointLaw P X Y) (g * testBC k) f| ≤
      meshError R N + ((∫ x, R.loss k N x ∂R.law) + δ * ‖k‖) := by
  let _ : IsProbabilityMeasure (timeVol 1) := dtProb.prop
  let b : ℝ × Ω → ST := fun w => (w.1,U w.swap)
  have hm : Measurable b := measurable_fst.prodMk (hU.comp measurable_swap)
  have hz : UnitRow (mark Y f) := hf.comp (measurable_fst.prodMk (hY.comp measurable_snd))
  have hK' := hK.comp measurable_swap
  have hrep := hc.represents hN hK' hA.swap (hGrid_int R.support R.meas R.nn R.int hN) hz hr g hg
  have hg' : UnitTest (g ∘ b) := ⟨hg.measurable.comp hm,fun x => hg.bound _⟩
  have hk' : ∀ x, |(testBC k ∘ b) x| ≤ ‖k‖ := fun x => test_bound _ _ _
  have hki : Integrable (testBC k ∘ b) (onTime 1 P) :=
    (integrable_const ‖k‖).mono' ((testBC k).continuous.measurable.comp hm).aestronglyMeasurable
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).le.trans (hk' x))
  have hs' : ∀ᵐ x ∂onTime 1 P, |(cellAverage hN hK').apply g x - (g ∘ b) x| ≤ δ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem
      (μ := volume) (s := Ioc (0:ℝ) 1) measurableSet_Ioc)] with x hx
    change |avg g x.1 (K x.swap) - g (x.1,U x.swap)| ≤ δ
    rw [hs]
    exact he _ (Ioc_subset_Icc_self hx) _
  have ha := unit_pair_spread ((cellAverage hN hK').preserve g hg) hg' hz hA.swap hki hδ hk' hs'
  have ht := R.transfer_bound hN hb hU hA k
  rw [← integral_prod_swap (μ := P) (ν := dt₁)
    (fun x => |A x - testValue k x.2 (U x)|)] at ht
  refine (abs_sub_le _ _ _).trans (add_le_add (mesh_difference (R:=R) hfp hN hg hr) ?_)
  rw [hrep,testPath_fine (U := U ∘ Prod.swap) hX hY (hU.comp measurable_swap) hp _
    hf.measurable]
  simp only [mul_apply,mul_assoc]
  exact ha.trans (add_le_add_left ht _)

end LSV.ProductMeasure.Spread
