module

public import Lane_Product.GridLimits
public import Lane_Product.Halfline
public import LSV.GridContinuousLimit

@[expose] public section

/-!
# §8. Weak convergence of Borel-weighted fixed-time laws.

The weight is a bounded Borel function of the base coordinate only.
We specialize the §7 occupation mapping theorem to a Dirac time law,
then apply the fixed-marginal approximation. No regularity of the
coarse labels in the path topology is required.
-/
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal unitInterval BoundedContinuousFunction
namespace LSV.ProductMeasure
open Forward GridStop

variable {Ω : Type*} [MeasurableSpace Ω]

def tilt (P : ProbabilityMeasure Ω) {w : Ω → ℝ} (hw : UnitRow w) : FiniteMeasure Ω :=
  ⟨(P : Measure Ω).withDensity (fun x => ENNReal.ofReal (w x)),
    isFiniteMeasure_withDensity (by
      rw [← ofReal_integral_eq_lintegral_ofReal (hw.integrable (Λ := (P : Measure Ω)))
        (Eventually.of_forall fun x => (hw.bound x).1)]
      exact ENNReal.ofReal_ne_top)⟩

theorem tilt_mass_le (P : ProbabilityMeasure Ω) {w : Ω → ℝ} (hw : UnitRow w) :
    (tilt P hw : Measure Ω).real univ ≤ 1 := by
  have hi := integral_flux (μ := (P : Measure Ω)) (Λ := (tilt P hw : Measure Ω))
    rfl hw.measurable (Eventually.of_forall fun x => (hw.bound x).1) (fun _ => 1)
  simpa using (show (∫ x, (1:ℝ) ∂(tilt P hw : Measure Ω)) ≤
    ∫ x, (1:ℝ) ∂(P : Measure Ω) from by
      rw [hi]
      simp only [mul_one]
      exact integral_mono hw.integrable (integrable_const _) fun x => (hw.bound x).2)

theorem pathCDF_eq (P : Measure Ω) [IsFiniteMeasure P] {X : ℝ × Ω → ℝ}
    (hX : Measurable X) (v : Point) :
    pathCDF P X v = (P.map fun w => X (v.1,w)).real (Iic v.2) := by
  have he : Measurable (fun w => X (v.1,w)) :=
    hX.comp (measurable_const.prodMk measurable_id)
  rw [measureReal_def,Measure.map_apply he measurableSet_Iic,← measureReal_def]
  have ha := integral_indicator_one (μ := P) (he (measurableSet_Iic (a := v.2)))
  simpa [pathCDF,indicator] using ha

theorem pathCDF_unit (P : Measure Ω) [IsFiniteMeasure P] {X : ℝ × Ω → ℝ}
    (hX : Measurable X) (hp : P.real univ ≤ 1) : UnitRow (pathCDF P X) := by
  refine ⟨cdf_measurable hX, fun v => ?_⟩
  rw [pathCDF_eq P hX]
  have he : Measurable (fun w => X (v.1,w)) :=
    hX.comp (measurable_const.prodMk measurable_id)
  rw [measureReal_def,Measure.map_apply he measurableSet_Iic,← measureReal_def]
  exact ⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans hp⟩

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] {z : Z → ℝ}
  {μ : ℕ → ProbabilityMeasure (SkorokhodD01 × Z)}
  {ν : ProbabilityMeasure (SkorokhodD01 × Z)}
  {q : I → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure Z}

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem UnitRow.snd (hz : UnitRow z) :
    UnitRow (fun w : SkorokhodD01 × Z => z w.2) :=
  ⟨hz.measurable.comp measurable_snd,fun w => hz.bound w.2⟩

def weightedSlice (V : ProbabilityMeasure (SkorokhodD01 × Z)) (hz : UnitRow z)
    (t : I) : FiniteMeasure ℝ :=
  (tilt V hz.snd).map fun w => w.1 t

def timeAtom (t : I) : ProbabilityMeasure I := ⟨Measure.dirac t,inferInstance⟩

theorem weightedSlice_integral (V : ProbabilityMeasure (SkorokhodD01 × Z)) (hz : UnitRow z)
    (t : I) (f : ℝ →ᵇ ℝ) :
    (∫ x, f x ∂(weightedSlice V hz t : Measure ℝ)) =
      FixedBase.test (observed (timeAtom t) V) (f.compContinuous ⟨Prod.fst,continuous_fst⟩)
        Prod.snd (fun y => z y.2) := by
  have he : Measurable (fun w : SkorokhodD01 × Z => w.1 t) :=
    joint_eval_measurable.comp (measurable_fst.prodMk measurable_const)
  have hφ : Measurable (fun y : I × SkorokhodD01 × Z => f (y.2.1 y.1) * z y.2.2) :=
    (f.continuous.measurable.comp observable.fst).mul
      (hz.measurable.comp measurable_snd.snd)
  rw [weightedSlice,FiniteMeasure.toMeasure_map,integral_map he.aemeasurable
    f.continuous.aestronglyMeasurable,integral_flux (μ := (V : Measure (SkorokhodD01 × Z)))
      (Λ := (tilt V hz.snd : Measure (SkorokhodD01 × Z))) rfl hz.snd.measurable
    (Eventually.of_forall fun w => (hz.snd.bound w).1),
    test_as_observed _ _ _ (w := fun y : I × Z => z y.2) (hz.measurable.comp measurable_snd), timeTest,
    ProbabilityMeasure.toMeasure_prod]
  change _ = ∫ y, f (y.2.1 y.1) * z y.2.2
    ∂(Measure.dirac t).prod (V : Measure (SkorokhodD01 × Z))
  have hmk : Measurable (Prod.mk t : (SkorokhodD01 × Z) → _) :=
    measurable_const.prodMk measurable_id
  rw [Measure.dirac_prod, integral_map hmk.aemeasurable
    hφ.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

/-- The exact §7 probability path limit suffices for every fixed coarse
Borel label and every deterministic time. -/
theorem weightedSlice_tendsto (h : ContinuousLimit q Q μ ν) (hz : UnitRow z) (t : I) :
    Tendsto (fun i => weightedSlice (μ i) hz t) atTop (𝓝 (weightedSlice ν hz t)) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp_rw [weightedSlice_integral]
  have hw : UnitRow (fun x : I × Z => z x.2) :=
    ⟨hz.measurable.comp measurable_snd,fun x => hz.bound x.2⟩
  have hob : ∀ i, (observed (timeAtom t) (μ i)).map Prod.snd = (timeAtom t).prod Q := by
    intro i
    rw [observed_base,h.fixed]
  have hbo : (observed (timeAtom t) ν).map Prod.snd = (timeAtom t).prod Q := by
    rw [observed_base,h.base]
  exact FixedBase.fixed_test_limit (p := Prod.snd) (Q := (timeAtom t).prod Q)
    (μ := fun i => observed (timeAtom t) (μ i)) (ν := observed (timeAtom t) ν)
    (occupation_tendsto (timeAtom t) h.weak (h.paths.mono fun _ hw => hw.1))
    continuous_snd hob hbo (f.compContinuous ⟨Prod.fst,continuous_fst⟩)
    (hw.integrable (Λ := ((timeAtom t).prod Q : Measure (I × Z))))

end LSV.ProductMeasure
