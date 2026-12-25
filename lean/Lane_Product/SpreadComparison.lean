module

public import Lane_Product.SpreadFlux
public import Lane_Product.BlockLimits
public import Lane_Product.LabelProjection
public import Lane_Product.TwoScale

@[expose] public section

/-!
# §§3,5,7,8. Bernstein block-to-limit product comparison.

No flux integrability, absolute continuity, or product convergence is
required here beyond the original weak reference input in §5. The
remaining path data are (1) the actual fine-block subflows, (2) the
conditional projections and two-scale row approximations, and (3) the
retained weak-star limit of the biased row. The two-scale estimates
may be supplied by `twoScale_transfer`.
-/
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal unitInterval
namespace LSV.ProductMeasure.Spread
open BernsteinGrid Forward

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] {time : ℝ → I} {T : ℝ} {q : ℝ → ProbabilityMeasure ℝ}
  {hq : Measurable q} {w : Point → ℝ}
  {μ : ℕ → ProbabilityMeasure (SkorokhodD01 × Z)}
  {ν : ProbabilityMeasure (SkorokhodD01 × Z)}
  {q₀ : I → ProbabilityMeasure ℝ} {Q₀ : ProbabilityMeasure Z}
  {n : ℕ → ℕ}

theorem Input.slab_cover (h : Input T q hq w) (m : ℕ) :
    ∀ᵐ x ∂law (occ T q hq) w,
      ∃ i : Fin (2^m), x ∈ openCell T m i ×ˢ Ioo (0:ℝ) 1 := by
  apply (Measure.ae_le_iff_absolutelyContinuous.mpr
    (show law (occ T q hq) w ≪ occ T q hq from weighted_ac _ _))
  have hc : ∀ᵐ x ∂occ T q hq, ∃ i : Fin (2^m), x.1 ∈ openCell T m i := by
    apply Measure.ae_compProd_of_ae_ae
    · simp only [ofPred_exists]
      exact MeasurableSet.iUnion fun _ => measurable_fst measurableSet_Ioo
    filter_upwards [openCell_cover h.length m] with t ht
    exact Eventually.of_forall fun _ => ht
  filter_upwards [hc,occ_support hq h.support] with x hx hx'
  obtain ⟨i,hi⟩ := hx
  exact ⟨i,hi,hx'⟩

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem Input.slabs (h : Input T q hq w) (ht : Measurable time)
    (ν : ProbabilityMeasure (SkorokhodD01 × Z)) {m : ℕ}
    {z : Fin (2^m) → Z → ℝ} (hz : ∀ i, UnitRow (z i)) :
    Slabs (law (occ T q hq) w) (openCell T m) (fun _ => Ioo (0:ℝ) 1)
      (fun i => labelCDF time ν (hz i)) :=
  ⟨fun _ => isOpen_Ioo,fun _ => isOpen_Ioo,h.slab_cover _,
    fun _ => pathCumulative (measurable_evalPath ht)⟩

/-- For one fixed bounded factor test. The subsequence indices for the
fine generations need not match the coarse labels or the degrees. -/
theorem Input.product_limsup
    (h : Input T q hq w) (hn : ∀ i, 2 ≤ n i) (hn' : Tendsto n atTop atTop)
    (hc : GridStop.ContinuousLimit q₀ Q₀ μ ν) (ht : Measurable time)
    {Rj Pj : ℕ → Point → ℝ} {R P : Point → ℝ}
    {Rco Pco : ℕ → ℕ → Point → ℝ} {rco : ℕ → Point → ℝ}
    {z : (m : ℕ) → Fin (2^m) → Z → ℝ} (hz : ∀ m i, UnitRow (z m i))
    {fco : ℕ → ℝ × Z → ℝ}
    (he : ∀ m i, ∀ t ∈ openCell T m i, ∀ y, fco m (t,y) = z m i y)
    (hRj : ∀ j, UnitRow (Rj j)) (hPj : ∀ j, UnitRow (Pj j))
    (hR : UnitRow R) (hRc : ∀ m j, UnitRow (Rco m j))
    (hPc : ∀ m j, UnitRow (Pco m j)) (hrc : ∀ m, UnitRow (rco m))
    (hW : RowWeakStar (law (occ T q hq) w) Pj P)
    (hr : TwoScale (law (occ T q hq) w) Rj Rco)
    (hp : TwoScale (law (occ T q hq) w) Pj Pco)
    (hl : TwoScale (law (occ T q hq) w) (fun _ => R) (fun m _ => rco m))
    (ho : ∀ m, Projected T time ν (occ T q hq) (fco m) (rco m))
    (hb : ∀ m l, ∀ᶠ j in atTop, BlockCover time (μ j) (hz m l) (n j)
      (gridQ T q (n j)) (gridF T (spatialL q w) (n j)) (gridH T (spatialL q w) (n j))
      (Rco m j) (Pco m j) (openCell T m l))
    (ζ : Point → ℝ) (hζ : Integrable ζ (law (occ T q hq) w))
    (hζ₀ : ∀ᵐ x ∂law (occ T q hq) w, 0 ≤ ζ x) :
    limsup (fun j => ∫ x, ζ x * (Rj j x * Pj j x) ∂law (occ T q hq) w) atTop ≤
      ∫ x, ζ x * (R x * P x) ∂law (occ T q hq) w := by
  let : IsFiniteMeasure (law (occ T q hq) w) := law_finite h.integrable h.nonneg
  have hgrid := h.convergence hn hn'
  refine product_limsup_of_tests h.reference (fun m => h.slabs ht ν (hz m))
    hRj hPj hR hRc hPc hrc hW
    (coarseApprox_of_twoScale hRj hPj hR hRc hPc hrc hr hp hl) ?_ ζ hζ hζ₀
  intro m
  exact testedLimits_of_blocks hc ht (hz m) hgrid (hRc m) (hPc m)
    (fun l => (ho m).slab ht (hz m l) (openCell_time h.length m l) (he m l)) (hb m)

end LSV.ProductMeasure.Spread
