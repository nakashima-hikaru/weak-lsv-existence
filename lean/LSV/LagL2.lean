/-
§6. Strong L²(dt) convergence in each square-integrable path;
averaging is contractive also for finite products by Tonelli.
-/
module

public import LSV.LagConvergence

@[expose] public section

noncomputable section
open MeasureTheory Filter Set LSV.Statement
open scoped Topology ENNReal

namespace LSV.Lag
variable {T : ℝ}

theorem lag_memLp (hT : 0 < T) (f : ℝ → ℝ) (n : ℕ) :
    MemLp (lag T f n) 2 (volume.restrict (Ioc 0 T)) := by
  rw [memLp_two_iff_integrable_sq (lag_integrable hT f n).aestronglyMeasurable]
  have h := (step_int (mesh_pos hT n).le (2^n) f (fun x => x^2)).1
  rwa [domain] at h

theorem triplet (a b c : ℝ) :
    (a+b-c)^2 ≤ 3*(a^2+b^2+c^2) := by
  nlinarith [sq_nonneg (a-b),sq_nonneg (a+c),sq_nonneg (b+c)]

theorem lag_L2 (hT : 0 < T) {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) :
    Tendsto (fun n => ∫ x in Ioc 0 T, (lag T f n x-f x)^2) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have htwo : ENNReal.ofReal (2:ℝ) = 2 := by
    rw [← one_add_one_eq_two,ENNReal.ofReal_add zero_le_one zero_le_one]
    norm_num
  have hfr := hf
  rw [← htwo] at hfr
  obtain ⟨g,hfg,hg⟩ := MemLp.exists_boundedContinuous_integral_rpow_sub_le
    (by norm_num : (0:ℝ) < 2) hfr (show 0 < ε/12 by positivity)
  rw [htwo] at hg
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs] at hfg
  have hl := lag_cont_error hT g (J := fun x => x^2) (continuous_id.pow 2) (by norm_num)
  filter_upwards [hl.eventually (gt_mem_nhds (show 0 < ε/12 by positivity))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
  have hi := lag_memLp hT f n
  have hj := lag_memLp hT g n
  have hab := (hi.sub hj).integrable_sq
  have hbc := (hj.sub hg).integrable_sq
  have hfc := (hf.sub hg).integrable_sq
  have hb := integral_mono (hi.sub hf).integrable_sq
    (((hab.add hbc).add hfc).const_mul 3) (fun x => by
      simp only [Pi.sub_apply]
      convert triplet (lag T f n x-lag T g n x) (lag T g n x-g x) (f x-g x) using 1
      ring_nf)
  erw [integral_const_mul,integral_add (hab.add hbc) hfc,integral_add hab hbc] at hb
  simp only [Pi.sub_apply] at hb
  have h₁ := lag_two hT (hf.integrable (by norm_num)) (hg.integrable (by norm_num)) hfc n
  linarith

end LSV.Lag
