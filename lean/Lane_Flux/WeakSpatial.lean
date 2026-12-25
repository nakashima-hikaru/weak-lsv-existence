module

public import Lane_Flux.Sampled

@[expose] public section

/-!
# §5. Uniform half-cell displacement and weak projection

A continuous weight is evaluated at the node; the test itself is integrated
over the full cell. This simultaneously covers B_h σ and the weighted b_h.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace LSV.BernsteinGrid

def cellAvg (N k : ℕ) (g : ℝ → ℝ) :=
  (N:ℝ) * ∫ x in cell N k, g x ∂spreadVol

def weightedCells (N : ℕ) (μ : Measure ℝ) (v : ℝ → ℝ) :=
  steps N (fun k ↦ (N:ℝ) * (v (site N k) * mass μ N k))

lemma average_error (g : ℝ →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ k ≤ N, |cellAvg N k g - g (site N k)| ≤ ε := by
  have hc := (isCompact_Icc (a := (-1:ℝ)) (b := 2)).uniformContinuousOn_of_continuous
    g.continuous.continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hc ε hε
  filter_upwards [eventually_gt_atTop 0,tendsto_mesh_half.eventually_lt_const hδ] with N hN h
  intro k hk
  have hs : site N k ∈ Icc (-1:ℝ) 2 :=
    Icc_subset_Icc (by norm_num) (by norm_num) (site_mem hN hk)
  have he : cellAvg N k g - g (site N k) =
      (N:ℝ) * ∫ x in cell N k, g x - g (site N k) ∂spreadVol := by
    rw [integral_sub ((g.integrable spreadVol).integrableOn) (integrable_const _),
      setIntegral_const,cell_length hN hk,smul_eq_mul,mul_sub,
      ← mul_assoc (N:ℝ) (N:ℝ)⁻¹,mul_inv_cancel₀ (by exact_mod_cast hN.ne'),one_mul]
    rfl
  rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N),← Real.norm_eq_abs]
  have hbd (x : ℝ) (hx : x ∈ cell N k) : ‖g x-g (site N k)‖ ≤ ε := by
    rw [← dist_eq_norm]
    apply (hd x (cell_subset hN hk hx) _ hs _).le
    rw [Real.dist_eq]
    exact (cell_near hx).trans_lt h
  have ha := norm_setIntegral_le_of_norm_le_const (measure_lt_top spreadVol _) hbd
  rw [cell_length hN hk] at ha
  refine (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg N)).trans ?_
  rw [mul_left_comm, mul_inv_cancel₀ (by exact_mod_cast hN.ne'), mul_one]

lemma weightedCells_integral (N : ℕ) (μ : Measure ℝ) (v : ℝ → ℝ) (g : ℝ →ᵇ ℝ) :
    (∫ x, weightedCells N μ v x * g x ∂spreadVol) =
      ∑ k ∈ Finset.range (N+1), v (site N k) * cellAvg N k g * mass μ N k := by
  let a (k : ℕ) := (N:ℝ) * (v (site N k) * mass μ N k)
  have he (x : ℝ) : weightedCells N μ v x * g x =
      ∑ k ∈ Finset.range (N+1), (cell N k).indicator (fun y ↦ a k * g y) x := by
    unfold weightedCells steps
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : x ∈ cell N k <;> simp [h,a]
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _ ↦
    ((g.integrable spreadVol).const_mul (a k)).indicator (cell_meas N k))]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_indicator (cell_meas N k),integral_const_mul,cellAvg]
  unfold a
  ring

lemma weightedCells_error {N : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hs : ∀ᵐ u ∂μ, u ∈ Icc (0:ℝ) 1) (v g : ℝ →ᵇ ℝ) {δ : ℝ}
    (he : ∀ k ≤ N, |cellAvg N k g - g (site N k)| ≤ δ) :
    |(∫ x, weightedCells N μ v x * g x ∂spreadVol) -
      ∫ u, bern N u (fun k ↦ v (site N k)*g (site N k)) ∂μ| ≤
        ‖v‖ * δ * μ.real univ := by
  rw [weightedCells_integral, integrated_basis hs, ← Finset.sum_sub_distrib,
    ← mass_sum hs N, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  have ht := mass_nonneg hs N k
  have hv : |v (site N k)| ≤ ‖v‖ := v.norm_coe_le_norm _
  rw [← sub_mul,← mul_sub,abs_mul,abs_of_nonneg ht,abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hv
    (he k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) (abs_nonneg _) (norm_nonneg _)) ht

lemma bern_integral_limit {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hs : ∀ᵐ u ∂μ, u ∈ Icc (0:ℝ) 1) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ u, bern N u (fun k ↦ g (site N k)) ∂μ) atTop
      (𝓝 (∫ u, g u ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
    (fun n ↦ (bern_continuous _ _).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ hs.mono fun _ hu ↦ bern_norm g n hu) ?_
  filter_upwards [hs] with u hu
  exact point_approx g ⟨u,hu⟩

theorem weightedCells_weak {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hs : ∀ᵐ u ∂μ, u ∈ Icc (0:ℝ) 1) (v g : ℝ →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ x, weightedCells N μ v x * g x ∂spreadVol) atTop
      (𝓝 (∫ u, v u*g u ∂μ)) := by
  let A (N : ℕ) := ∫ x, weightedCells N μ v x * g x ∂spreadVol
  let B (N : ℕ) := ∫ u, bern N u (fun k ↦ v (site N k)*g (site N k)) ∂μ
  have hB : Tendsto B atTop (𝓝 (∫ u, v u*g u ∂μ)) := bern_integral_limit hs (v*g)
  have hA : Tendsto (fun N ↦ A N - B N) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ,hδ,hsmall⟩ := exists_pos_mul_lt hε (‖v‖ * μ.real univ)
    filter_upwards [average_error g hδ] with n h
    rw [Real.dist_eq,sub_zero]
    exact (weightedCells_error hs v g h).trans_lt (by rwa [mul_right_comm])
  simpa only [sub_add_cancel,zero_add] using hA.add hB

theorem spreadMass_weak {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hs : ∀ᵐ u ∂μ, u ∈ Icc (0:ℝ) 1) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ x, spreadMass N μ x * g x ∂spreadVol) atTop
      (𝓝 (∫ u, g u ∂μ)) := by
  simpa only [weightedCells, BoundedContinuousFunction.const_apply,one_mul,spreadMass]
    using weightedCells_weak hs (BoundedContinuousFunction.const ℝ (1:ℝ)) g

end LSV.BernsteinGrid
