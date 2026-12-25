module

public import Lane_Flux.Contraction

@[expose] public section

/-!
# §5. Cell interpolation of continuous functions

The coefficient N/(N+1) is retained until the pointwise limit. This
argument treats the two outside half-cells by dominated convergence
on the whole extended interval.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace LSV.BernsteinGrid

def cellScale (N : ℕ) : ℝ := (N:ℝ) / ((N:ℝ)+1)

def sampled (N : ℕ) (f : ℝ → ℝ) :=
  steps N (fun k ↦ cellScale N * f (site N k))

lemma cellScale_range (N : ℕ) : cellScale N ∈ Icc (0:ℝ) 1 := by
  unfold cellScale
  exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩

lemma sampled_bound (N : ℕ) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    |sampled N f x| ≤ ‖f‖ := by
  by_cases h : ∃ k ≤ N, x ∈ cell N k
  · obtain ⟨k,hk,hx⟩ := h
    rw [sampled,steps_eq _ hk hx, abs_mul, abs_of_nonneg (cellScale_range N).1]
    simpa only [one_mul,Real.norm_eq_abs] using
      mul_le_mul (cellScale_range N).2 (f.norm_coe_le_norm (site N k))
        (norm_nonneg _) zero_le_one
  · push Not at h
    rw [sampled,steps_zero _ h,abs_zero]
    exact norm_nonneg _

lemma extendUnit_bound (f : ℝ →ᵇ ℝ) (x : ℝ) : |extendUnit f x| ≤ ‖f‖ := by
  by_cases h : x ∈ Icc (0:ℝ) 1
  · rw [extendUnit,indicator_of_mem h,← Real.norm_eq_abs]
    exact f.norm_coe_le_norm x
  · rw [extendUnit,indicator_of_notMem h,abs_zero]
    exact norm_nonneg _

lemma tendsto_mesh_half : Tendsto (fun N : ℕ ↦ (N:ℝ)⁻¹ / 2) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ ↦ (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [zero_div] using h.div_const 2

lemma cellScale_tendsto : Tendsto cellScale atTop (𝓝 1) := by
  have h : Tendsto (fun N : ℕ ↦ (N:ℝ)+1) atTop atTop := by
    refine tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop
    intro n
    exact le_add_of_nonneg_right zero_le_one
  have h' : Tendsto (fun N : ℕ ↦ ((N:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub h'
  rw [sub_zero] at ht
  refine ht.congr fun n ↦ ?_
  unfold cellScale
  field_simp
  ring

lemma cell_out {x : ℝ} (hx : x ∉ Icc (0:ℝ) 1) :
    ∀ᶠ N in atTop, ∀ k ≤ N, x ∉ cell N k := by
  rcases not_and_or.mp (show ¬(0 ≤ x ∧ x ≤ 1) from hx) with h|h
  · filter_upwards [eventually_gt_atTop 0,
      tendsto_mesh_half.eventually_lt_const (show 0 < -x by linarith)] with N hN he
    intro k hk hx'
    linarith [(abs_sub_le_iff.mp (cell_near hx')).2,(site_mem hN hk).1]
  · filter_upwards [eventually_gt_atTop 0,
      tendsto_mesh_half.eventually_lt_const (show 0 < x-1 by linarith)] with N hN he
    intro k hk hx'
    linarith [(abs_sub_le_iff.mp (cell_near hx')).1,(site_mem hN hk).2]

lemma sampled_tendsto (f : ℝ →ᵇ ℝ) (x : ℝ) :
    Tendsto (fun N ↦ sampled N f x) atTop (𝓝 (extendUnit f x)) := by
  by_cases h : x ∈ Icc (0:ℝ) 1
  · have he (N : ℕ) : ∃ k ≤ N, 0 < N → x ∈ cell N k := by
      by_cases hn : 0 < N
      · obtain ⟨k,hk,hx⟩ := cell_cover hn h
        exact ⟨k,hk,fun _ ↦ hx⟩
      · exact ⟨0,Nat.zero_le _,fun h' ↦ (hn h').elim⟩
    choose k hk hx using he
    have hs : Tendsto (fun N ↦ site N (k N)) atTop (𝓝 x) := by
      apply tendsto_iff_norm_sub_tendsto_zero.2
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ tendsto_mesh_half
      filter_upwards [eventually_gt_atTop 0] with N hn
      rw [Real.norm_eq_abs,abs_sub_comm]
      exact cell_near (hx N hn)
    rw [extendUnit,indicator_of_mem h,← one_mul (f x)]
    refine (cellScale_tendsto.mul (f.continuous.continuousAt.tendsto.comp hs)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hn
    exact (steps_eq (fun j ↦ cellScale N * f (site N j)) (hk N) (hx N hn)).symm
  · rw [extendUnit,indicator_of_notMem h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [cell_out h] with N hn
    exact (steps_zero _ hn).symm

theorem sampled_L1 (f : ℝ →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ x, |sampled N f x - extendUnit f x| ∂spreadVol) atTop (𝓝 0) := by
  have hi := extendUnit_int (f.integrable unitVol)
  have h : Tendsto (fun N ↦ ∫ x, |sampled N f x - extendUnit f x| ∂spreadVol)
      atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂spreadVol)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * ‖f‖)
      (fun n ↦ (((steps_int n _).sub hi).abs).1) (integrable_const _) ?_ ?_
    · intro N
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_abs]
      exact (abs_sub _ _).trans (by linarith [sampled_bound N f x,extendUnit_bound f x])
    · filter_upwards with x
      simpa using ((sampled_tendsto f x).sub (tendsto_const_nhds (x := extendUnit f x))).abs
  simpa only [integral_zero] using h

end LSV.BernsteinGrid
