module

public import Lane_Flux.Centered
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

/-!
# §5, bernsteinL1. Signed densities, with time

The limit is in L¹ on the full extended rectangle, not solely at the
nodes or after restricting the approximations to the unit interval.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace LSV.BernsteinGrid

theorem project_L1 {g : ℝ → ℝ} (hg : Integrable g unitVol) :
    Tendsto (fun N ↦ ∫ y, |project N g y - extendUnit g y| ∂spreadVol)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨f,hf,hfi⟩ := hg.exists_boundedContinuous_integral_sub_le
    (show 0 < ε/4 by positivity)
  simp only [Real.norm_eq_abs] at hf
  have ht := (project_continuous_L1 f).eventually_lt_const (show 0 < ε/2 by positivity)
  filter_upwards [ht,eventually_gt_atTop 0] with N hN hn
  have ha := project_contraction hn hg hfi
  have hb := spatial_triangle (project_int N g) (project_int N f) (extendUnit_int hg)
  have hc := spatial_triangle (project_int N f) (extendUnit_int hfi) (extendUnit_int hg)
  rw [extendUnit_dist] at hc
  have hle : (∫ u, |f u-g u| ∂unitVol) ≤ ε/4 := by
    simp_rw [abs_sub_comm (f _) (g _)]
    exact hf
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ ↦ abs_nonneg _))]
  linarith

def timeProject (N : ℕ) (g : ST → ℝ) (z : ST) :=
  project N (fun u ↦ g (z.1,u)) z.2

def timeExtend (g : ST → ℝ) (z : ST) :=
  extendUnit (fun u ↦ g (z.1,u)) z.2

lemma timeExtend_meas {g : ST → ℝ} (hg : Measurable g) : Measurable (timeExtend g) := by
  have he : timeExtend g = (Prod.snd ⁻¹' Icc (0:ℝ) 1).indicator g := by
    funext z
    by_cases h : z.2 ∈ Icc (0:ℝ) 1 <;> simp [timeExtend,extendUnit,h]
  rw [he]
  exact hg.indicator (measurable_snd measurableSet_Icc)

lemma timeSteps_meas {N : ℕ} {v : ℕ → ℝ → ℝ}
    (hv : ∀ k, Measurable (v k)) :
    Measurable (fun z : ST ↦ steps N (fun k ↦ v k z.1) z.2) := by
  unfold steps
  apply Finset.measurable_sum
  intro k _
  have he : (fun z : ST ↦ (cell N k).indicator (fun _ ↦ v k z.1) z.2) =
      (Prod.snd ⁻¹' cell N k).indicator (fun z : ST ↦ v k z.1) := by
    funext z
    by_cases h : z.2 ∈ cell N k <;> simp [h]
  rw [he]
  exact ((hv k).comp measurable_fst).indicator (measurable_snd (cell_meas N k))

lemma timeProject_meas {g : ST → ℝ} (hg : Measurable g) (N : ℕ) :
    Measurable (timeProject N g) := by
  unfold timeProject project
  apply timeSteps_meas (v := fun k t ↦ (N:ℝ) * binMoment N k (fun u ↦ g (t,u)))
  intro k
  have h : Measurable (fun x : ST ↦ g x * bin N x.2 k) :=
    hg.mul ((bin_continuous N k).measurable.comp measurable_snd)
  exact measurable_const.mul (h.stronglyMeasurable.integral_prod_right' (ν := unitVol)).measurable

lemma project_abs_all (N : ℕ) {f : ℝ → ℝ}
    (hf : Integrable f unitVol) :
    (∫ y, |project N f y| ∂spreadVol) ≤ ∫ u, |f u| ∂unitVol := by
  by_cases hN : 0 < N
  · exact project_abs_bound hN hf
  · have he : N = 0 := by omega
    subst N
    simpa [project,steps] using (integral_nonneg (μ := unitVol)
      (f := fun u ↦ |f u|) (fun _ ↦ abs_nonneg _))

lemma extended_abs (f : ℝ → ℝ) :
    (∫ y, |extendUnit f y| ∂spreadVol) = ∫ u, |f u| ∂unitVol := by
  simpa [extendUnit] using extendUnit_dist f (fun _ ↦ 0)

lemma timeProject_int {T : ℝ} {g : ST → ℝ} (hm : Measurable g)
    (hg : Integrable g (rectVol T)) (N : ℕ) :
    Integrable (timeProject N g) (spreadRect T) := by
  have h := timeProject_meas hm N
  apply (integrable_prod_iff h.aestronglyMeasurable).2
  refine ⟨Eventually.of_forall (fun t ↦ project_int N (fun u ↦ g (t,u))), ?_⟩
  apply hg.abs.integral_prod_left.mono'
    (h.norm.stronglyMeasurable.integral_prod_right' (ν := spreadVol)).aestronglyMeasurable
  filter_upwards [hg.prod_right_ae] with t ht
  let f (u : ℝ) := g (t,u)
  change ‖∫ y, ‖project N f y‖ ∂spreadVol‖ ≤ ∫ u, |f u| ∂unitVol
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (integral_nonneg (fun _ ↦ abs_nonneg _))]
  exact project_abs_all (f := f) N ht

lemma timeExtend_int {T : ℝ} {g : ST → ℝ} (hm : Measurable g)
    (hg : Integrable g (rectVol T)) : Integrable (timeExtend g) (spreadRect T) := by
  apply (integrable_prod_iff (timeExtend_meas hm).aestronglyMeasurable).2
  refine ⟨hg.prod_right_ae.mono (fun _ ht ↦ extendUnit_int ht), ?_⟩
  apply hg.abs.integral_prod_left.congr
  filter_upwards with t
  simp only [Real.norm_eq_abs]
  exact (extended_abs (fun u ↦ g (t,u))).symm

lemma projected_error_bound (N : ℕ) {f : ℝ → ℝ} (hf : Integrable f unitVol) :
    ‖∫ y, |project N f y - extendUnit f y| ∂spreadVol‖ ≤ 2 * ∫ u, |f u| ∂unitVol := by
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ ↦ abs_nonneg _))]
  have h1 := spatial_triangle (project_int N f)
    (integrable_const (0:ℝ)) (extendUnit_int hf)
  simp only [sub_zero,zero_sub,abs_neg,extended_abs] at h1
  linarith [project_abs_all N hf]

theorem bernsteinL1 {T : ℝ} {g : ST → ℝ} (hm : Measurable g)
    (hg : Integrable g (rectVol T)) :
    Tendsto (fun N ↦ ∫ x, |timeProject N g x - timeExtend g x| ∂spreadRect T)
      atTop (𝓝 0) := by
  let E (N : ℕ) (z : ST) := |timeProject N g z - timeExtend g z|
  have he (N : ℕ) : Integrable (E N) (spreadRect T) :=
    ((timeProject_int hm hg N).sub (timeExtend_int hm hg)).abs
  have ht : Tendsto (fun N ↦ ∫ t, ∫ y, E N (t,y) ∂spreadVol ∂timeVol T)
      atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂timeVol T)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun t ↦ 2 * ∫ u, |g (t,u)| ∂unitVol)
      (fun n ↦ (he n).integral_prod_left.1)
      (hg.abs.integral_prod_left.const_mul _) ?_ ?_
    · intro N
      filter_upwards [hg.prod_right_ae] with t ht
      exact projected_error_bound N (f := fun u ↦ g (t,u)) ht
    · filter_upwards [hg.prod_right_ae] with t ht
      exact project_L1 (g := fun u ↦ g (t,u)) ht
  rw [integral_zero] at ht
  exact ht.congr fun N ↦ (integral_prod _ (he N)).symm

end LSV.BernsteinGrid
