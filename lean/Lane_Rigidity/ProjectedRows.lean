/-
§8. The kernel r extracted by disintegration of the actual limiting
occupation represents all continuous tests simultaneously. A separate
conditional unit row is available for *any* bounded time/base label,
with no standard-Borel assumption on the source of the label.
-/
module

public import Lane_Rigidity.ConditionalPush
public import Lane_Product.CellTransfer
public import Lane_Product.LabelProjection
public import Lane_RateUI.Left

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology unitInterval

namespace LSV.GridKernel
open Young BernsteinGrid RigidityGrid RateControl RateApprox GridStop ProductMeasure

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsFiniteMeasure P]
  {q : Measure ST} [IsFiniteMeasure q] {X : E → ST} {Y : E → V}

theorem test_unit (K : Kernel ST V) [IsMarkovKernel K] {f : V → ℝ}
    (hf : UnitRow f) : UnitRow (kernelTest K f) := by
  refine ⟨(hf.measurable.stronglyMeasurable.integral_kernel (κ := K)).measurable,
    fun x => ⟨integral_nonneg fun y => (hf.bound y).1,?_⟩⟩
  change (∫ y, f y ∂K x) ≤ 1
  exact (integral_mono hf.integrable (integrable_const (1:ℝ))
    (fun y => (hf.bound y).2)).trans_eq (by simp)

theorem exists_weighted_push {a : E → ℝ} (hX : Measurable X)
    (hp : P.map X = q) (ha : UnitRow a) :
    ∃ r : ST → ℝ, UnitRow r ∧ weighted q r = (weighted P a).map X := by
  let Y : E → V := fun w => ⟨1+a w,add_pos_of_pos_of_nonneg one_pos (ha.bound w).1⟩
  let f : V → ℝ := fun y => min (max (y.val-1) 0) 1
  have hY : Measurable Y := (measurable_const.add ha.measurable).subtype_mk
  have hf : UnitRow f := by
    refine ⟨((measurable_subtype_coe.sub measurable_const).max measurable_const).min
      measurable_const,fun y => ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩⟩
  have he : f ∘ Y = a := by
    funext w
    change min (max (1+a w-1) 0) 1 = a w
    rw [add_sub_cancel_left,max_eq_left (ha.bound w).1,min_eq_left (ha.bound w).2]
  let L := P.map (fun w => (X w,Y w))
  have hl : L.fst = q := (Measure.fst_map_prodMk hX hY).trans hp
  have hj : L = q ⊗ₘ conditioned L :=
    (conditioned_joint L).symm.trans (congrArg (fun μ => μ ⊗ₘ conditioned L) hl)
  refine ⟨_,test_unit (conditioned L) hf,?_⟩
  exact (weighted_push hX hY hj hf.measurable hf.bound).trans
    (congrArg (fun y => (weighted P y).map X) he)

variable {Z : Type*} [MeasurableSpace Z] {qZ : Measure Z} {T : ℝ} {time : ℝ → I}
  {ν : ProbabilityMeasure (SkorokhodD01 × Z)} {R : Reference}

theorem projected_exists {a : ℝ × Z → ℝ}
    (ht : Measurable time) (hP : (jointTime T ν).map (timePrice time) = q)
    (ha : UnitRow a) :
    ∃ r : ST → ℝ, UnitRow r ∧ Projected T time ν q a r :=
  exists_weighted_push (timePrice_meas ht) hP (ha.comp timeBase_meas)

theorem projected_sequence {a : ℕ → ℝ × Z → ℝ}
    (ht : Measurable time) (hP : (jointTime T ν).map (timePrice time) = q)
    (ha : ∀ j, UnitRow (a j)) :
    ∃ r : ℕ → ST → ℝ, ∀ j, UnitRow (r j) ∧ Projected T time ν q (a j) (r j) :=
  Classical.axiomOfChoice fun j => projected_exists ht hP (ha j)

def pathSpot (time : ℝ → I) (w : (SkorokhodD01 × Z) × ℝ) := w.1.1 (time w.2)

theorem pathSpot_meas (ht : Measurable time) : Measurable (pathSpot (Z := Z) time) :=
  (measurable_evalPath ht).comp measurable_swap

theorem pathSpot_price (ht : Measurable time)
    (hP : (jointTime 1 ν).map (timePrice time) = R.law) :
    ((ν : Measure (SkorokhodD01 × Z)).prod dt₁).map (fun w => (w.2,pathSpot time w)) = R.law := by
  have h₀ : ((ν : Measure (SkorokhodD01 × Z)).prod dt₁).map Prod.swap = jointTime 1 ν := Measure.prod_swap
  rw [← h₀,Measure.map_map (timePrice_meas ht) measurable_swap] at hP
  exact hP

theorem pathSpot_joint (S : Steps qZ) (ht : Measurable time)
    (hP : (jointTime 1 ν).map (timePrice time) = R.law) :
    (jointTime 1 ν).map (fun w => (timePrice time w,positive (S.v w.2.2 w.1))) =
      R.law ⊗ₘ limitRow S (ν : Measure (SkorokhodD01 × Z)) Prod.snd (pathSpot time) := by
  have hy : Measurable (fun w : ℝ × SkorokhodD01 × Z => positive (S.v w.2.2 w.1)) :=
    positive_meas.comp (S.measurable_v.comp (measurable_snd.snd.prodMk measurable_fst))
  have h₀ : ((ν : Measure (SkorokhodD01 × Z)).prod dt₁).map Prod.swap = jointTime 1 ν := Measure.prod_swap
  rw [← h₀,Measure.map_map ((timePrice_meas ht).prodMk hy) measurable_swap]
  exact limitRow_joint S measurable_snd (pathSpot_meas ht) (pathSpot_price ht hP)

/-- For the same price projection as the product comparison. -/
theorem projected_limitRow (S : Steps qZ) (ht : Measurable time)
    (hP : (jointTime 1 ν).map (timePrice time) = R.law)
    {f : V → ℝ} (hf : UnitRow f) :
    Projected 1 time ν R.law (fun x => f (positive (S.v x.2 x.1)))
      (kernelTest (limitRow S (ν : Measure (SkorokhodD01 × Z)) Prod.snd (pathSpot time)) f) := by
  have hy : Measurable (fun w : ℝ × SkorokhodD01 × Z => positive (S.v w.2.2 w.1)) :=
    positive_meas.comp (S.measurable_v.comp (measurable_snd.snd.prodMk measurable_fst))
  exact weighted_push (timePrice_meas ht) hy (pathSpot_joint S ht hP) hf.measurable hf.bound

end LSV.GridKernel
