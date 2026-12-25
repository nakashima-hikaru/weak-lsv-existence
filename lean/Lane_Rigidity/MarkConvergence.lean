/-
Section 8. Convergence on (0,∞) in the actual base law. Continuous
tests need not have a limit at 0 or ∞. The a.e. path assumption
is enough: no L¹ bound on the target under the entire product.
-/
module

public import Lane_Rigidity.ProjectedRows

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology unitInterval

namespace LSV.GridKernel
open Young BernsteinGrid RigidityGrid RateControl RateApprox GridStop ProductMeasure

variable {Z : Type*} [MeasurableSpace Z] {Q : Measure Z} [IsFiniteMeasure Q]

omit [IsFiniteMeasure Q] in
theorem mark_ae (S : Steps Q) {f : V → ℝ} (hc : Continuous f) (hf : UnitRow f) :
    ∀ᵐ z ∂Q, Tendsto (fun j => ∫ t, |f (positive (S.step j z t)) -
      f (positive (S.v z t))| ∂dt₁) atTop (𝓝 0) := by
  filter_upwards [S.limit,S.target_int,Measure.ae_ae_of_ae_prod S.positive_v] with z hl hi hv
  have hm : TendstoInMeasure dt₁ (fun j => S.step j z) atTop (S.v z) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    have h := ENNReal.tendsto_ofReal hl
    rw [ENNReal.ofReal_zero] at h
    refine h.congr fun j => ?_
    have hi' := (S.section_int j z).sub hi
    rw [eLpNorm_one_eq_lintegral_eNorm hi'.aestronglyMeasurable]
    exact ofReal_integral_norm_eq_lintegral_eNorm hi'
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms,_,ha⟩ := (hm.comp hns).exists_seq_tendsto_ae
  refine ⟨ms,?_⟩
  have hz : (0:ℝ) = ∫ _t, (0:ℝ) ∂dt₁ := by simp
  conv_rhs => rw [hz]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro j
    exact (absdiff_meas (hf.measurable.comp (positive_meas.comp
      ((S.measurable_step _).comp measurable_prodMk_left))) (hf.measurable.comp
        (positive_meas.comp (S.measurable_v.comp measurable_prodMk_left)))).aestronglyMeasurable
  · exact integrable_const _
  · intro j
    refine Eventually.of_forall fun t => ?_
    simp only [Real.norm_eq_abs,abs_abs]
    exact abs_sub_le_window (hf.bound _) (hf.bound _)
  · filter_upwards [ha,hv] with t ht hv'
    have ht' : Tendsto (fun i => positive (S.step (ns (ms i)) z t)) atTop
        (𝓝 (positive (S.v z t))) := by
      rw [tendsto_subtype_rng,positive_value hv']
      exact ht.congr (fun i => (positive_value (S.positive_step _ _ _)).symm)
    simpa only [Function.comp_apply,sub_self,abs_zero] using ((hc.continuousAt.tendsto.comp ht').sub_const
      (f (positive (S.v z t)))).abs

theorem mark_L1 (S : Steps Q) {f : V → ℝ} (hc : Continuous f) (hf : UnitRow f)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun j => ∫ p, |f (positive (S.step (φ j) p.2 p.1)) -
      f (positive (S.v p.2 p.1))| ∂(timeVol 1).prod Q) atTop (𝓝 0) := by
  let F : ℕ → ℝ × Z → ℝ := fun j p =>
    |f (positive (S.step j p.2 p.1)) - f (positive (S.v p.2 p.1))|
  have hm (j : ℕ) : Measurable (F j) :=
    (absdiff_meas (hf.measurable.comp (positive_meas.comp (S.measurable_step j)))
      (hf.measurable.comp (positive_meas.comp S.measurable_v))).comp measurable_swap
  have hb (j : ℕ) (p : ℝ × Z) : ‖F j p‖ ≤ 1 := by
    simp only [F,Real.norm_eq_abs,abs_abs]
    exact abs_sub_le_window (hf.bound _) (hf.bound _)
  have hi (j : ℕ) : Integrable (F j) (dt₁.prod Q) :=
    (integrable_const (1:ℝ)).mono' (hm j).aestronglyMeasurable (Eventually.of_forall (hb j))
  have hl : Tendsto (fun j => ∫ z, ∫ t, F j (t,z) ∂dt₁ ∂Q) atTop (𝓝 0) := by
    have hz : (0:ℝ) = ∫ _z, (0:ℝ) ∂Q := by simp
    conv_rhs => rw [hz]
    apply tendsto_integral_of_dominated_convergence (fun _ => ∫ _t, (1:ℝ) ∂dt₁)
      (fun j => (hi j).integral_prod_right.aestronglyMeasurable) (integrable_const _)
    · intro j
      filter_upwards [(hi j).prod_left_ae] with z hz'
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono hz'.norm (integrable_const (1:ℝ)) (fun t => hb j (t,z)))
    · exact mark_ae S hc hf
  exact (hl.comp hφ).congr (fun j => (integral_prod_symm _ (hi (φ j))).symm)

end LSV.GridKernel
