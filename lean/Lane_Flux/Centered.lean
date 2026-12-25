module

public import Lane_Flux.Sampled

@[expose] public section

/-!
# §5. Recover the cell projection from its sampled values

The total spatial error for a bounded continuous test is bounded by
Bernstein approximation of the continuous function v ↦ |f(u)-f(v)|
at the point u. This form does not require choosing a modulus of continuity.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace LSV.BernsteinGrid

def oscTest (f : ℝ →ᵇ ℝ) (u : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun v ↦ |f u - f v|, by fun_prop⟩ (2 * ‖f‖) (by
    intro x y
    have h (v : ℝ) : |f u - f v| ≤ 2 * ‖f‖ := by
      apply (abs_sub _ _).trans
      have hx := f.norm_coe_le_norm u
      have hy := f.norm_coe_le_norm v
      rw [Real.norm_eq_abs] at hx hy
      linarith
    change dist |f u - f x| |f u - f y| ≤ 2 * ‖f‖
    rw [Real.dist_eq,abs_sub_le_iff]
    constructor <;> linarith [h x,h y,abs_nonneg (f u - f x),abs_nonneg (f u - f y)])

def bernOsc (N : ℕ) (f : ℝ →ᵇ ℝ) (u : ℝ) :=
  bern N u (fun k ↦ |f u - f (site N k)|)

lemma bernOsc_continuous (N : ℕ) (f : ℝ →ᵇ ℝ) :
    Continuous (bernOsc N f) := by
  have h := bern_joint N (fun k x ↦ |f x.2-f (site N k)|) (by intro k; fun_prop)
  exact h.comp (show Continuous (fun u : ℝ ↦ ((0:ℝ),u)) from
      continuous_const.prodMk continuous_id)

lemma bernOsc_bound (N : ℕ) (f : ℝ →ᵇ ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    ‖bernOsc N f u‖ ≤ 2 * ‖f‖ := by
  apply (bern_norm (oscTest f u) N hu).trans
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro v
  change ‖|f u - f v|‖ ≤ _
  rw [Real.norm_eq_abs,abs_abs]
  apply (abs_sub _ _).trans
  have hx := f.norm_coe_le_norm u
  have hy := f.norm_coe_le_norm v
  rw [Real.norm_eq_abs] at hx hy
  linarith

theorem bernOsc_limit {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (0:ℝ) 1) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ u, bernOsc N f u ∂μ) atTop (𝓝 0) := by
  have h : Tendsto (fun N ↦ ∫ u, bernOsc N f u ∂μ) atTop
      (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * ‖f‖)
      (fun n ↦ (bernOsc_continuous n f).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ hμ.mono fun _ hu ↦ bernOsc_bound n f hu) ?_
    filter_upwards [hμ] with u hu
    have ht := point_approx (oscTest f u) ⟨u,hu⟩
    change Tendsto (fun N ↦ bernOsc N f u) atTop (𝓝 |f u-f u|) at ht
    simpa only [sub_self,abs_zero] using ht
  simpa only [integral_zero] using h

lemma bernOsc_integral (N : ℕ) (f : ℝ →ᵇ ℝ) :
    (∫ u, bernOsc N f u ∂unitVol) =
       ∑ k ∈ Finset.range (N+1), binMoment N k (fun u ↦ |f u - f (site N k)|) := by
  have hint (k : ℕ) : Integrable (fun u ↦ |f u-f (site N k)|) unitVol :=
    ((f.integrable unitVol).sub (integrable_const _)).abs
  unfold binMoment
  rw [← integral_finsetSum _ (fun k _ ↦ binMoment_int (hint k) N k)]
  apply integral_congr_ae
  filter_upwards [unitVol_support] with u hu
  exact bern_expand hu.1 hu.2 N _

lemma project_sampled_bound {N : ℕ} (hN : 0 < N) (f : ℝ →ᵇ ℝ) :
    (∫ y, |project N f y-sampled N f y| ∂spreadVol) ≤
      ∫ u, bernOsc N f u ∂unitVol := by
  simp_rw [project,sampled,steps_dist]
  rw [steps_integral hN,bernOsc_integral]
  apply Finset.sum_le_sum
  intro k hk
  have hb := bin_integral (n := N) (k := k) (Nat.le_of_lt_succ (Finset.mem_range.1 hk))
  have he : (N:ℝ)*binMoment N k f - cellScale N * f (site N k) =
      N * binMoment N k (fun u ↦ f u-f (site N k)) := by
    have hg := bin_integrable unitVol_support N k
    unfold binMoment
    simp_rw [sub_mul]
    rw [integral_sub (binMoment_int (f.integrable unitVol) N k)
      (hg.const_mul _), integral_const_mul,
      show (∫ u, bin N u k ∂unitVol) = 1 / ((N:ℝ)+1) from hb,cellScale]
    ring
  rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N),← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast hN.ne'),one_mul]
  exact binMoment_abs N k

lemma spatial_triangle {μ : Measure ℝ} {f g a : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (ha : Integrable a μ) :
    (∫ x, |f x-a x| ∂μ) ≤ (∫ x, |f x-g x| ∂μ) + ∫ x, |g x-a x| ∂μ := by
  have i : Integrable (fun x ↦ |f x-g x|) μ := (hf.sub hg).abs
  have j : Integrable (fun x ↦ |g x-a x|) μ := (hg.sub ha).abs
  rw [← integral_add i j]
  apply integral_mono ((hf.sub ha).abs) (i.add j)
  exact fun x ↦ abs_sub_le (f x) (g x) (a x)

theorem project_continuous_L1 (f : ℝ →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ y, |project N f y - extendUnit f y| ∂spreadVol)
      atTop (𝓝 0) := by
  have h := (bernOsc_limit unitVol_support f).add (sampled_L1 f)
  rw [zero_add] at h
  refine squeeze_zero' (Eventually.of_forall (fun _ ↦ integral_nonneg (fun _ ↦ abs_nonneg _)))
    ?_ h
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hsa : Integrable (sampled N f) spreadVol := steps_int _ _
  exact (spatial_triangle (project_int N f) hsa (extendUnit_int (f.integrable unitVol))).trans
    (add_le_add (project_sampled_bound hN f) le_rfl)

end LSV.BernsteinGrid
