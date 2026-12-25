/-
Section 6. Pathwise convergence of preceding-block
averages. No boundedness, continuity or time-zero trace of v is assumed.
-/
module

public import LSV.LagBudget
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section
open MeasureTheory Filter Set LSV.Statement
open scoped Topology ENNReal BoundedContinuousFunction

namespace LSV.Lag
variable {T : ℝ}

theorem mesh_limit (T : ℝ) : Tendsto (mesh T) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

theorem lag_bound (hT : 0 < T) (g : ℝ →ᵇ ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Ioc 0 T) :
    ‖lag T g n x‖ ≤ ‖g‖ := by
  have h := mesh_pos hT n
  obtain ⟨k,hk,hx'⟩ := cover h.le (2^n) (x := x) (by rwa [domain])
  rw [lag,step_eq h.le hk hx']
  cases k with
  | zero => simp [meanBefore]
  | succ k =>
    rw [average_succ,norm_div,Real.norm_eq_abs (r := mesh T n),abs_of_pos h,
      div_le_iff₀ h]
    conv_rhs => rw [← length h.le k]
    exact norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun y _ => g.norm_coe_le_norm y

theorem lag_point (hT : 0 < T) (g : ℝ →ᵇ ℝ) {x : ℝ} (hx : x ∈ Ioc 0 T) :
    Tendsto (fun n => lag T g n x) atTop (𝓝 (g x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨η,hη,hc⟩ := Metric.continuousAt_iff.mp (g.continuous.continuousAt (x := x))
    (ε/2) (half_pos hε)
  filter_upwards [(mesh_limit T).eventually (gt_mem_nhds hx.1),
    (mesh_limit T).eventually (gt_mem_nhds (half_pos hη))] with n hn hn'
  have h := mesh_pos hT n
  obtain ⟨k,hk,hx'⟩ := cover h.le (2^n) (x := x) (by rwa [domain])
  rw [lag,step_eq h.le hk hx',dist_eq_norm_sub]
  cases k with
  | zero =>
    have hh : x ≤ mesh T n := by simpa using hx'.2
    exact (hn.not_ge hh).elim
  | succ k =>
    have hi : IntegrableOn g (B (mesh T n) k) := g.continuous.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
    have hj : IntegrableOn (fun _ : ℝ => g x) (B (mesh T n) k) :=
      integrableOn_const measure_Ioc_lt_top.ne
    have hi' : ((∫ y in B (mesh T n) k, g y)/mesh T n - g x) =
        (∫ y in B (mesh T n) k, g y - g x) / mesh T n := by
      rw [integral_sub hi hj,setIntegral_const,length h.le,smul_eq_mul,
        sub_div,mul_div_cancel_left₀ _ h.ne']
    rw [average_succ,hi',norm_div,Real.norm_eq_abs (r := mesh T n),abs_of_pos h]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    rw [div_le_iff₀ h]
    have hh := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := B (mesh T n) k)
      (f := fun y => g y - g x) (C := ε/2) measure_Ioc_lt_top
    rw [length h.le] at hh
    apply hh
    intro y hy
    rw [← dist_eq_norm_sub]
    apply le_of_lt
    apply hc
    rw [Real.dist_eq,abs_lt]
    simp only [B,mem_Ioc,Nat.cast_succ] at hx' hy
    constructor <;> nlinarith [hx'.1,hx'.2,hy.1,hy.2]

theorem lag_cont_error (hT : 0 < T) (g : ℝ →ᵇ ℝ) {J : ℝ → ℝ} (hJ : Continuous J)
    (h₀ : J 0 = 0) :
    Tendsto (fun n => ∫ x in Ioc 0 T, J (lag T g n x - g x)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℝ) (2*‖g‖)).exists_bound_of_continuousOn
    hJ.continuousOn
  conv_rhs => rw [← show (∫ _x in Ioc 0 T, (0:ℝ)) = 0 by simp]
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · intro n
    exact hJ.comp_aestronglyMeasurable ((lag_integrable hT g n).aestronglyMeasurable.sub
      g.continuous.aestronglyMeasurable)
  · exact integrableOn_const measure_Ioc_lt_top.ne
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    apply hC
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (norm_sub_le _ _).trans (by rw [two_mul]; exact add_le_add (lag_bound hT g n hx) (g.norm_coe_le_norm x))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simpa only [Function.comp_def,sub_self,h₀] using (hJ.tendsto _).comp ((lag_point hT g hx).sub
      (tendsto_const_nhds (x := g x)))

theorem lag_L1 (hT : 0 < T) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 T)) :
    Tendsto (fun n => ∫ x in Ioc 0 T, ‖lag T f n x - f x‖) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨g,hfg,hg⟩ := Integrable.exists_boundedContinuous_integral_sub_le hf
    (show 0 < ε/4 by positivity)
  have hl := lag_cont_error hT g continuous_norm norm_zero
  filter_upwards [hl.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
  have hi := lag_integrable hT f n
  have hj := lag_integrable hT g n
  have hb := integral_mono ((hi.sub hf).norm)
    ((((hi.sub hj).norm).add (hj.sub hg).norm).add (hf.sub hg).norm) (fun x => by
      change ‖lag T f n x - f x‖ ≤ ‖lag T f n x - lag T g n x‖ +
        ‖lag T g n x - g x‖ + ‖f x - g x‖
      rw [← dist_eq_norm_sub,← dist_eq_norm_sub,← dist_eq_norm_sub,← dist_eq_norm_sub,
        dist_comm (f x)]
      exact le_trans (dist_triangle _ (g x) _) (add_le_add_left (dist_triangle _ _ _) _))
  erw [integral_add ((hi.sub hj).norm.add (hj.sub hg).norm) (hf.sub hg).norm,
    integral_add (hi.sub hj).norm (hj.sub hg).norm] at hb
  simp only [Pi.sub_apply] at hb
  linarith [lag_one hT hf hg n]

end LSV.Lag
