module

public import Lane_Product.ObservedKernel

@[expose] public section

/-!
# §8. Construction of the coarse scalar rows by exact atom integrals.

There are no conditional kernel choices on null cells. The extension
outside the price cells is zero. Clipping is inert on the time interval
used by the equations, including the interfaces of blocks.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace LSV.ProductMeasure.Spread
open BernsteinGrid Coarse RateControl

variable {κ ι : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {N : ℕ} {R : RateControl.Reference} {G : Blocks R N κ ι}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {v d : Ω × ℝ → ℝ} (H : Observed G P v d)
  {z : ℝ × Ω → ℝ} {r p : ST → ℝ}

def boundedRow (f : ℝ → Node N → ℝ) (x : ST) := max 0 (min (nodeRow N f x) 1)

theorem boundedRow_unit {f : ℝ → Node N → ℝ}
    (hf : ∀ i, Measurable fun t => f t i) : UnitRow (boundedRow f) := by
  have hm : Measurable (nodeRow N f) := by
    apply timeSteps_meas (v := fun i t => extend (f t) i)
    intro i
    by_cases hi : i < N + 1
    · simpa only [BernsteinGrid.extend,dite_eq_left hi] using hf ⟨i,hi⟩
    · simp only [BernsteinGrid.extend,dite_eq_right hi]
      exact measurable_const
  exact ⟨measurable_const.max (hm.min measurable_const),
    fun x => ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩⟩

theorem boundedRow_at {f : ℝ → Node N → ℝ} {t y : ℝ} {k : Node N}
    (hy : y ∈ cell N k.val) (hf : f t k ∈ Icc (0:ℝ) 1) :
    boundedRow f (t,y) = f t k := by
  rw [boundedRow,nodeRow,steps_eq _ (Nat.le_of_lt_succ k.isLt) hy,extend_node,
      min_eq_left hf.2,max_eq_right hf.1]

omit [MeasurableSingletonClass κ] in
theorem mass_meas (hz : UnitRow z) (i : ι) (k : Node N) :
    Measurable (fun t => observedMass H z i t k) := by
  let A : Set (ℝ × Ω) := {x | H.node x.swap = k ∧ H.label x.swap = i}
  have hA : MeasurableSet A :=
    (measurableSet_eq_fun (H.know.comp measurable_swap) measurable_const).inter
      (measurableSet_eq_fun (H.mark.comp measurable_swap) measurable_const)
  have he : (fun t => observedMass H z i t k) = fun t =>
      ∫ w, A.indicator z (t,w) ∂P := by
    funext t
    rw [observedMass,← integral_indicator (atomSet_meas H t k i)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro w
    by_cases h : w ∈ atomSet H t k i
    · exact (indicator_of_mem h _).trans (indicator_of_mem
        (show (t,w) ∈ A from h) z).symm
    · exact (indicator_of_notMem h _).trans (indicator_of_notMem
        (show (t,w) ∉ A from h) z).symm
  rw [he]
  exact (hz.measurable.indicator hA).stronglyMeasurable.integral_prod_right'.measurable

def rBase (z : ℝ × Ω → ℝ) (t : ℝ) (k : Node N) :=
  total (observedMass H z) t k / Q R.q N t k

def pBase (z : ℝ × Ω → ℝ) (t : ℝ) (k : Node N) :=
  Split.weight (G.block t).v (fun i => observedMass H z i t k) /
    (Q R.q N t k * G.mean t k)

def coarseR (z : ℝ × Ω → ℝ) := boundedRow (rBase H z)
def coarseP (z : ℝ × Ω → ℝ) := boundedRow (pBase H z)

omit [MeasurableSingletonClass κ] in
theorem coarseR_unit (hz : UnitRow z) : UnitRow (coarseR H z) := by
  apply boundedRow_unit
  intro k
  exact Measurable.div (Finset.measurable_sum _ fun i _ => mass_meas H hz i k) (R.Q_meas k)

theorem coarseP_unit (hz : UnitRow z) : UnitRow (coarseP H z) := by
  apply boundedRow_unit
  intro k
  exact Measurable.div (Finset.measurable_sum _ fun i _ =>
    (GridKernel.label_meas G i).subtype_val.mul (mass_meas H hz i k))
    ((R.Q_meas k).mul (G.mean_meas k))

omit [MeasurableSingletonClass κ] in
theorem coarse_on (hz : UnitRow z) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (k : Node N) {y : ℝ} (hy : y ∈ cell N k.val) :
    coarseR H z (t,y) = ordinary (G.block t) (observedMass H z) t k ∧
    coarseP H z (t,y) = biased (G.block t) (observedMass H z) t k := by
  have hs := observed_bounds H hz ht k
  have hq := R.Q_pos ht k
  have hw := (G.block t).solution.positive t (G.covers t ht) k
  have he : (G.block t).q = R.q := G.price _
  have hr : rBase H z t k ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hs i).1) hq.le,
      (div_le_one hq).mpr ?_⟩
    rw [← G.columns ht]
    exact Finset.sum_le_sum fun i _ => (hs i).2
  have hp : pBase H z t k ∈ Icc (0:ℝ) 1 := by
    rw [pBase,← G.weight ht]
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg ((G.block t).hv i).le (hs i).1) hw.le,(div_le_one hw).mpr ?_⟩
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hs i).2 ((G.block t).hv i).le
  rw [coarseR,coarseP,boundedRow_at hy hr,boundedRow_at hy hp,rBase,ordinary,he,
    pBase,← G.weight ht]
  exact ⟨rfl,rfl⟩

omit [MeasurableSingletonClass κ] in
theorem coarse_slices (hz : UnitRow z) :
    SliceRows H z (coarseR H z) (coarseP H z) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact fun k _ hy => coarse_on H hz (Ioc_subset_Icc_self ht) k hy

end LSV.ProductMeasure.Spread
