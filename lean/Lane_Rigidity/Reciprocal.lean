/-
§8. A bounded continuous transform of the means passes to the
limit in measure, and in L¹ under the finite flux. This proof by
subsequences does not require a finite untruncated first-moment
integral over the base.
-/
module

public import Lane_Rigidity.MeanLimit

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Young

variable {X : Type*} [MeasurableSpace X] {δ : ℝ}

/-- Reciprocal with a denominator floor only for the approximation. -/
def clippedInv (δ z : ℝ) : ℝ := 1 / max z δ

theorem clippedInv_continuous (hδ : 0 < δ) : Continuous (clippedInv δ) := by
  exact continuous_const.div (continuous_id.max continuous_const)
    fun z => (hδ.trans_le (le_max_right z δ)).ne'

theorem clippedInv_bounds (hδ : 0 < δ) (z : ℝ) :
    0 < clippedInv δ z ∧ clippedInv δ z ≤ 1 / δ :=
  ⟨one_div_pos.mpr (hδ.trans_le (le_max_right _ _)),
    one_div_le_one_div_of_le hδ (le_max_right _ _)⟩

theorem abs_sub_le_window {a b C : ℝ} (ha : 0 ≤ a ∧ a ≤ C) (hb : 0 ≤ b ∧ b ≤ C) :
    |a-b| ≤ C := by
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_self _ hb.1).trans ha.2,(sub_le_self _ ha.1).trans hb.2⟩

theorem clippedInv_abs_sub (hδ : 0 < δ) (x y : ℝ) :
    |clippedInv δ x - clippedInv δ y| ≤ 1 / δ :=
  abs_sub_le_window ⟨(clippedInv_bounds hδ x).1.le,(clippedInv_bounds hδ x).2⟩
    ⟨(clippedInv_bounds hδ y).1.le,(clippedInv_bounds hδ y).2⟩

variable {μ : Measure X} [IsFiniteMeasure μ] {m : ℕ → X → ℝ} {g : X → ℝ}

theorem clippedInv_inMeasure (hδ : 0 < δ) (hm : ∀ j, Measurable (m j))
    (ht : TendstoInMeasure μ m atTop g) :
    TendstoInMeasure μ (fun j x => clippedInv δ (m j x)) atTop (fun x => clippedInv δ (g x)) := by
  have hc := clippedInv_continuous hδ
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun j => (hc.measurable.comp (hm j)).aestronglyMeasurable)).mpr
  intro s hs
  obtain ⟨k,hk,h⟩ := (exists_seq_tendstoInMeasure_atTop_iff
    (fun j => (hm j).aestronglyMeasurable)).mp ht s hs
  exact ⟨k,hk,h.mono fun _ hx => (hc.tendsto _).comp hx⟩

theorem clippedInv_L1 (hδ : 0 < δ) (hm : ∀ j, Measurable (m j)) (hg : Measurable g)
    (ht : TendstoInMeasure μ m atTop g) :
    Tendsto (fun j => ∫ x, |clippedInv δ (m j x) - clippedInv δ (g x)| ∂μ) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have ht' := clippedInv_inMeasure hδ hm ht
  obtain ⟨ms, _, ha⟩ := TendstoInMeasure.exists_seq_tendsto_ae
    fun ε hε => (ht' ε hε).comp hns
  have hc := (clippedInv_continuous hδ).measurable
  refine ⟨ms,?_⟩
  have he : (0:ℝ) = ∫ _x, (0:ℝ) ∂μ := (integral_zero _ _).symm
  rw [he]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1 / δ)
  · intro j
    simpa only [Real.norm_eq_abs, Pi.sub_apply, Function.comp_apply] using
      ((hc.comp (hm (ns (ms j)))).sub (hc.comp hg)).norm.aestronglyMeasurable (μ := μ)
  · exact integrable_const _
  · intro j
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_abs]
    exact clippedInv_abs_sub hδ _ _
  · filter_upwards [ha] with x hx
    simpa only [sub_self, abs_zero] using
      (hx.sub (tendsto_const_nhds (x := clippedInv δ (g x)))).abs

theorem meanVersion_reciprocal (hδ : 0 < δ) {α : X → ℝ} (hα : Measurable α)
    {Rj : ℕ → Kernel X V} {R : Kernel X V}
    (ht : TendstoInMeasure μ (fun j x => (firstMoment (Rj j) x).toReal) atTop
      (meanVersion α R)) :
    Tendsto (fun j => ∫ x, |clippedInv δ (firstMoment (Rj j) x).toReal -
      clippedInv δ (meanVersion α R x)| ∂μ) atTop (𝓝 0) :=
  clippedInv_L1 hδ (fun _ => (firstMoment_measurable _).ennreal_toReal)
    (meanVersion_measurable hα R) ht

end LSV.Young
