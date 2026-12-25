/-
§8. Only the continuous *comparison* test is read at nearby
nodes. Nothing asserts that the limiting Borel function has good
pointwise values on the countable union of grids.
-/
module

public import Lane_Rigidity.ReferenceTransfer

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace LSV.Young

variable {X : Type*} [MeasurableSpace X] {ν μ : Measure X} [IsFiniteMeasure μ]
  {H : X → ℝ} {Hj : ℕ → X → ℝ} {δ : ℝ}
  {m : ℕ → X → ℝ} {g c : X → ℝ} {S : ℕ → X → X}

theorem node_test_limit [TopologicalSpace X] [OpensMeasurableSpace X]
    (hδ : 0 < δ) (hm : ∀ j, Measurable (m j))
    (hS : ∀ j, Measurable (S j))
    (hs : ∀ᵐ x ∂μ, Tendsto (fun j => S j x) atTop (𝓝 x))
    (hc : Continuous c) (hb : ∀ x, 0 ≤ c x ∧ c x ≤ 1 / δ)
    (hl : TendstoInMeasure μ m atTop g) :
    Tendsto (fun j => ∫ x, |clippedInv δ (m j x) - c (S j x)| ∂μ)
      atTop (𝓝 (∫ x, |clippedInv δ (g x) - c x| ∂μ)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have ht := clippedInv_inMeasure hδ hm hl
  obtain ⟨ms, hms, ha⟩ := TendstoInMeasure.exists_seq_tendsto_ae
    fun ε hε => (ht ε hε).comp hns
  refine ⟨ms,?_⟩
  apply tendsto_integral_of_dominated_convergence (fun _ => 1 / δ)
  · intro j
    exact (absdiff_meas ((clippedInv_continuous hδ).measurable.comp (hm _))
      (hc.measurable.comp (hS _))).aestronglyMeasurable
  · exact integrable_const _
  · intro j
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_sub_le_window ⟨(clippedInv_bounds hδ _).1.le,(clippedInv_bounds hδ _).2⟩ (hb _)
  · filter_upwards [ha,hs] with x hx hx'
    exact (hx.sub ((hc.tendsto x).comp (hx'.comp (hns.comp hms.tendsto_atTop)))).abs

theorem node_weight_limit [TopologicalSpace X] [OpensMeasurableSpace X]
    (hδ : 0 < δ)
    (hH : Integrable H ν) (hn : ∀ᵐ x ∂ν, 0 ≤ H x)
    (he : μ = ν.withDensity (fun x => ENNReal.ofReal (H x)))
    (hi : ∀ j, Integrable (Hj j) ν)
    (ht : Tendsto (fun j => ∫ x, |Hj j x - H x| ∂ν) atTop (𝓝 0))
    (hm : ∀ j, Measurable (m j))
    (hS : ∀ j, Measurable (S j))
    (hs : ∀ᵐ x ∂μ, Tendsto (fun j => S j x) atTop (𝓝 x))
    (hc : Continuous c) (hb : ∀ x, 0 ≤ c x ∧ c x ≤ 1 / δ)
    (hl : TendstoInMeasure μ m atTop g) :
    Tendsto (fun j => ∫ x, Hj j x * |clippedInv δ (m j x) - c (S j x)| ∂ν)
      atTop (𝓝 (∫ x, |clippedInv δ (g x) - c x| ∂μ)) := by
  refine weight_limit (C := 1 / δ) hH hn he hi ht ?_ ?_
    (node_test_limit hδ hm hS hs hc hb hl)
  · intro j
    exact absdiff_meas ((clippedInv_continuous hδ).measurable.comp (hm _))
      (hc.measurable.comp (hS _))
  · intro j x
    rw [abs_abs]
    exact abs_sub_le_window ⟨(clippedInv_bounds hδ _).1.le,(clippedInv_bounds hδ _).2⟩ (hb _)

omit [IsFiniteMeasure μ] in
/-- The limiting analogue is an exact identity for every comparison
test. It uses only the specified time--state marginal. -/
theorem denom_limit_identity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → X} {q : Measure X} {α : X → ℝ} (hU : Measurable U)
    (hP : P.map U = q) (hα : Measurable α) (hi : Integrable α q)
    (h₀ : ∀ᵐ x ∂q, 0 ≤ α x)
    (he : μ = q.withDensity (fun x => ENNReal.ofReal (α x))) (hδ : 0 < δ)
    (hg : Measurable g) (hc : Measurable c) :
    (∫ w, α (U w) * |clippedInv δ (g (U w)) - c (U w)| ∂P) =
    ∫ x, |clippedInv δ (g x) - c x| ∂μ := by
  rw [integral_weight_eq hi h₀ he, ← hP]
  exact (integral_map hU.aemeasurable
    (hα.mul (absdiff_meas ((clippedInv_continuous hδ).measurable.comp hg) hc)).aestronglyMeasurable).symm

end LSV.Young
