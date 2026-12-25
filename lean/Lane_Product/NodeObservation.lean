module

public import Lane_Product.PathGrid
public import Lane_Product.CoarseTransition
public import Lane_Product.Piecewise

@[expose] public section

/-!
# Identifying the shifted path CDF from the weighted node masses.

The input can be supplied on the realization of the segment chain, so
one need not choose a measurable inverse of the path's node map.
-/

noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal unitInterval
namespace LSV.ProductMeasure
open BernsteinGrid Forward

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] {z : Z → ℝ}
  {V : ProbabilityMeasure (SkorokhodD01 × Z)} {N : ℕ} {n : Node N → ℝ}
  {time : ℝ → I} {t : ℝ}

/-- At one observation time, the weighted node masses represent
the weighted event law. This includes both endpoints of blocks. -/
def NodeObservation (V : ProbabilityMeasure (SkorokhodD01 × Z))
    (hz : UnitRow z) (u : I) (N : ℕ) (n : Node N → ℝ) :=
  ∀ x : ℝ, (weightedSlice V hz u : Measure ℝ).real (Iic x) =
    ∑ i : Node N, if site N i.val ≤ x then n i else 0

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem nodeObservation_of_realization {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → SkorokhodD01} {Y : Ω → Z} {U : Ω → Node N}
    (hX : Measurable X) (hY : Measurable Y) (hU : Measurable U)
    (hV : V = GridStop.jointLaw P X Y) (hz : UnitRow z) (u : I)
    (hu : ∀ᵐ w ∂P, X w u = site N (U w).val)
    (hn : ∀ i, n i = ∫ w, if U w = i then z (Y w) else 0 ∂P) :
    NodeObservation V hz u N n := by
  intro x
  have he : Measurable (fun w : SkorokhodD01 × Z => w.1 u) :=
    GridStop.joint_eval_measurable.comp (measurable_fst.prodMk measurable_const)
  let f := fun w : SkorokhodD01 × Z => if w.1 u ≤ x then (1:ℝ) else 0
  have hf : Measurable f := Measurable.ite (measurableSet_le he measurable_const)
    measurable_const measurable_const
  have hm : (weightedSlice V hz u : Measure ℝ).real (Iic x) =
      ∫ w, z w.2 * f w ∂(V : Measure (SkorokhodD01 × Z)) := by
    rw [weightedSlice,FiniteMeasure.toMeasure_map,measureReal_def,Measure.map_apply he
      measurableSet_Iic,← measureReal_def,← integral_indicator_one (he measurableSet_Iic),
      integral_flux (μ := (V : Measure (SkorokhodD01 × Z)))
        (Λ := (tilt V hz.snd : Measure (SkorokhodD01 × Z))) rfl hz.snd.measurable
        (Eventually.of_forall fun w => (hz.snd.bound w).1)]
    apply integral_congr_ae
    exact Eventually.of_forall fun w => by simp [f,indicator]
  rw [hm,hV]
  change (∫ w, z w.2 * f w ∂P.map (fun a => (X a,Y a))) = _
  have hz' : Measurable (fun w : SkorokhodD01 × Z => z w.2 * f w) :=
    hz.snd.measurable.mul hf
  rw [integral_map (hX.prodMk hY).aemeasurable hz'.aestronglyMeasurable]
  let g := fun (i : Node N) (w : Ω) =>
    if site N i.val ≤ x then (if U w = i then z (Y w) else 0) else 0
  have hg (i : Node N) : Integrable (g i) P := by
    unfold g
    by_cases hi : site N i.val ≤ x
    · simp only [ite_eq_left hi]
      have hi' : UnitRow (fun w => if U w = i then z (Y w) else 0) := by
        refine ⟨Measurable.ite (measurableSet_eq_fun hU measurable_const)
          (hz.measurable.comp hY) measurable_const, fun w => ?_⟩
        split
        · exact hz.bound _
        · simp
      exact hi'.integrable
    · simp [hi]
  have hsum : (∑ i : Node N, if site N i.val ≤ x then n i else 0) = ∫ w, ∑ i, g i w ∂P := by
    rw [integral_finsetSum _ (fun i _ => hg i)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : site N i.val ≤ x <;> simp [g,hi,hn i]
  rw [hsum]
  apply integral_congr_ae
  filter_upwards [hu] with w hw
  rw [Finset.sum_eq_single_of_mem (U w) (Finset.mem_univ _)]
  · by_cases hi : site N (U w).val ≤ x <;> simp [f,g,hw,hi]
  · intro i _ hi
    simp [g,Ne.symm hi]

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem NodeObservation.cdf {hz : UnitRow z}
    (h : NodeObservation V hz (time t) N n) (ht : Measurable time) (y : ℝ) :
    slide (labelCDF time V hz) (-((N:ℝ)⁻¹/2)) (t,y) = cumSlice N (extend n) y := by
  rw [slide,labelCDF_eq ht]
  dsimp only
  rw [h,cumSlice,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [extend_node]
  have he : site N i.val ≤ y + -((N:ℝ)⁻¹/2) ↔ site N i.val + (N:ℝ)⁻¹/2 ≤ y := by
    constructor <;> intro <;> linarith
  simp [he]

theorem slide_halves (S : Point → ℝ) (d : ℝ) (x : Point) :
    slide S (d/2) x = slide S (-(d/2)) (x.1,x.2+d) := by
  simp only [slide]
  congr 2
  ring

end LSV.ProductMeasure
