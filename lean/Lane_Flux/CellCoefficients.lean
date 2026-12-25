module

public import Lane_Flux.SliceMoments

@[expose] public section

/-!
# §5. Strong convergence with node-dependent multipliers

Apply the L¹ contraction to the untwisted density. The multipliers are
uniformly bounded and converge on the spatial support of this density.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace LSV.BernsteinGrid

def cellCoeff (N : ℕ) (v : ℝ → ℝ) (z : ST) :=
  steps N (fun k ↦ v (site N k)) z.2

lemma cellCoeff_meas (N : ℕ) (v : ℝ → ℝ) : Measurable (cellCoeff N v) :=
  (steps_meas N (fun k ↦ v (site N k))).comp measurable_snd

lemma cellCoeff_bound (N : ℕ) (v : ℝ →ᵇ ℝ) (z : ST) :
    ‖cellCoeff N v z‖ ≤ ‖v‖ := by
  by_cases h : ∃ k ≤ N, z.2 ∈ cell N k
  · obtain ⟨k,hk,hz⟩ := h
    rw [cellCoeff,steps_eq _ hk hz]
    exact v.norm_coe_le_norm _
  · push Not at h
    rw [cellCoeff,steps_zero _ h,norm_zero]
    exact norm_nonneg _

lemma cellCoeff_unit_limit (v : ℝ →ᵇ ℝ) {z : ST} (hz : z.2 ∈ Icc (0:ℝ) 1) :
    Tendsto (fun N ↦ cellCoeff N v z) atTop (𝓝 (v z.2)) := by
  have ht := (sampled_tendsto v z.2).div cellScale_tendsto one_ne_zero
  rw [extendUnit,indicator_of_mem hz,div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  obtain ⟨k,hk,h⟩ := cell_cover hN hz
  have hp : 0 < cellScale N := by unfold cellScale; positivity
  change sampled N v z.2 / cellScale N = cellCoeff N v z
  rw [sampled,cellCoeff,steps_eq _ hk h, steps_eq _ hk h,mul_div_cancel_left₀ _ hp.ne']

lemma cellCoeff_tail {T : ℝ} {g : ST → ℝ} (hg : Integrable g (spreadRect T))
    (hs : ∀ᵐ z ∂spreadRect T, g z ≠ 0 → z.2 ∈ Icc (0:ℝ) 1)
    (v : ℝ →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ z, |g z * cellCoeff N v z - g z * v z.2| ∂spreadRect T)
      atTop (𝓝 0) := by
  have he (N : ℕ) : Integrable (fun z ↦ |g z * cellCoeff N v z - g z * v z.2|)
      (spreadRect T) :=
    ((hg.mul_bdd (cellCoeff_meas N v).aestronglyMeasurable
      (ae_of_all _ (cellCoeff_bound N v))).sub
      (hg.mul_bdd (v.continuous.comp continuous_snd).aestronglyMeasurable
        (ae_of_all _ fun z ↦ v.norm_coe_le_norm z.2))).abs
  rw [← integral_zero (μ := spreadRect T) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence
    (fun z ↦ ‖g z‖ * (‖v‖ + ‖v‖)) (fun N ↦ (he N).1)
    (hg.norm.mul_const _) ?_ ?_
  · intro N
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_abs, ← mul_sub, ← Real.norm_eq_abs, norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (cellCoeff_bound N v z) (v.norm_coe_le_norm _)))
      (norm_nonneg _)
  · filter_upwards [hs] with z hz
    by_cases h : g z = 0
    · simp [h]
    · simpa only [sub_self,abs_zero] using
        (((cellCoeff_unit_limit v (hz h)).const_mul (g z)).sub_const (g z * v z.2)).abs

lemma self_extend {T : ℝ} {g : ST → ℝ}
    (hs : ∀ᵐ z ∂spreadRect T, g z ≠ 0 → z.2 ∈ Icc (0:ℝ) 1) :
    timeExtend g =ᵐ[spreadRect T] g := by
  filter_upwards [hs] with z hz
  by_cases h : z.2 ∈ Icc (0:ℝ) 1
  · simp [timeExtend,extendUnit,h]
  · simp [timeExtend,extendUnit,h,not_not.mp (mt hz h)]

theorem bernsteinL1_weighted {T : ℝ} {g : ST → ℝ} (hm : Measurable g)
    (hg : Integrable g (spreadRect T))
    (hs : ∀ᵐ z ∂spreadRect T, g z ≠ 0 → z.2 ∈ Icc (0:ℝ) 1)
    (v : ℝ →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ z, |timeProject N g z * cellCoeff N v z - g z * v z.2| ∂spreadRect T)
      atTop (𝓝 0) := by
  have hi := hg.mono_measure (rectVol_le_spread T)
  have hb : Tendsto (fun N ↦ ∫ z, |timeProject N g z - g z| ∂spreadRect T)
      atTop (𝓝 0) := by
    refine (bernsteinL1 hm hi).congr fun N ↦ integral_congr_ae ?_
    filter_upwards [self_extend hs] with z hz
    rw [hz]
  have ht := (hb.mul_const ‖v‖).add (cellCoeff_tail hg hs v)
  rw [zero_mul,zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
  intro N
  have hu := (timeProject_int hm hi N)
  have hci := (cellCoeff_meas N v).aestronglyMeasurable (μ := spreadRect T)
  have hcb := ae_of_all (spreadRect T) (cellCoeff_bound N v)
  have hvi : Integrable (fun z ↦ g z * v z.2) (spreadRect T) :=
    hg.mul_bdd (v.continuous.comp continuous_snd).aestronglyMeasurable
      (ae_of_all _ fun z ↦ v.norm_coe_le_norm z.2)
  have hti := ((hg.mul_bdd hci hcb).sub hvi).abs
  dsimp only
  rw [← integral_mul_const]
  have hleft : Integrable (fun z ↦ |timeProject N g z - g z| * ‖v‖) (spreadRect T) :=
    (hu.sub hg).abs.mul_const _
  have hright : Integrable (fun z ↦ |g z * cellCoeff N v z - g z * v z.2|) (spreadRect T) := hti
  rw [← integral_add hleft hright]
  apply integral_mono ((hu.mul_bdd hci hcb).sub hvi).abs
    (hleft.add hright)
  intro z
  change |timeProject N g z * cellCoeff N v z - g z * v z.2| ≤
    |timeProject N g z - g z| * ‖v‖ + |g z * cellCoeff N v z - g z * v z.2|
  apply (abs_sub_le _ (g z * cellCoeff N v z) _).trans
  rw [← sub_mul,abs_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (show |cellCoeff N v z| ≤ ‖v‖ from cellCoeff_bound N v z) (abs_nonneg _)) _

end LSV.BernsteinGrid
