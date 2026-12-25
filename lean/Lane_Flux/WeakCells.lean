module

public import Lane_Flux.WeakSpatial
public import Lane_Flux.StrongL1

@[expose] public section

/-!
# §5. The weak projection theorem on the time-space rectangle

The slice family ρ need not have uniformly bounded masses. The hypotheses
only use a.e. finiteness, integrability of total mass, support and measurable
moments. In particular no density of ρ is required.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace LSV.BernsteinGrid

def cellGrid (N : ℕ) (ρ : ℝ → Measure ℝ) (v : ℝ → ℝ) (z : ST) :=
  weightedCells N (ρ z.1) v z.2

lemma spatial_weighted_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hs : ∀ᵐ u ∂μ, u ∈ Icc (0:ℝ) 1) (N : ℕ) (v : ℝ →ᵇ ℝ) :
    (∫ x, ‖weightedCells N μ v x‖ ∂spreadVol) ≤ ‖v‖ * μ.real univ := by
  by_cases hN : 0 < N
  · have hle (x : ℝ) : ‖weightedCells N μ v x‖ ≤ ‖v‖ * spreadMass N μ x := by
      by_cases h : ∃ k ≤ N, x ∈ cell N k
      · obtain ⟨k,hk,hx⟩ := h
        rw [weightedCells,spreadMass,steps_eq _ hk hx,steps_eq _ hk hx,
          Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (mass_nonneg hs N k),
          abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N),mul_left_comm]
        exact mul_le_mul_of_nonneg_right (v.norm_coe_le_norm _)
          (mul_nonneg (Nat.cast_nonneg _) (mass_nonneg hs N k))
      · push Not at h
        simp only [weightedCells,spreadMass,steps_zero _ h,norm_zero,mul_zero,le_refl]
    have h1 : Integrable (weightedCells N μ v) spreadVol := steps_int _ _
    have h2 : Integrable (spreadMass N μ) spreadVol := steps_int _ _
    rw [← spreadMass_integral hN hs, ← integral_const_mul]
    exact integral_mono h1.norm (h2.const_mul _) hle
  · have h0 : N = 0 := by omega
    subst N
    simpa [weightedCells,steps] using
      (mul_nonneg (norm_nonneg v) (measureReal_nonneg (μ := μ) (s := univ)))

structure SliceFamily (T : ℝ) (ρ : ℝ → Measure ℝ) : Prop where
  support : ∀ᵐ t ∂timeVol T, IsFiniteMeasure (ρ t) ∧ ∀ᵐ u ∂ρ t, u ∈ Icc (0:ℝ) 1
  total : Integrable (fun t ↦ (ρ t).real univ) (timeVol T)
  moments : ∀ N k, Measurable (fun t ↦ mass (ρ t) N k)

variable {T : ℝ} {ρ : ℝ → Measure ℝ}

lemma SliceFamily.grid_meas (h : SliceFamily T ρ) (N : ℕ) (v : ℝ → ℝ) :
    Measurable (cellGrid N ρ v) :=
  timeSteps_meas (v := fun k t ↦ (N:ℝ) * (v (site N k) * mass (ρ t) N k))
    fun k ↦ measurable_const.mul (measurable_const.mul (h.moments N k))

lemma SliceFamily.grid_int (h : SliceFamily T ρ) (N : ℕ) (v : ℝ →ᵇ ℝ) :
    Integrable (cellGrid N ρ v) (spreadRect T) := by
  have hm := h.grid_meas N v
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  refine ⟨Eventually.of_forall fun t ↦
    (show Integrable (weightedCells N (ρ t) v) spreadVol from steps_int N _), ?_⟩
  apply (h.total.const_mul ‖v‖).mono'
    (hm.norm.stronglyMeasurable.integral_prod_right' (ν := spreadVol)).aestronglyMeasurable
  filter_upwards [h.support] with t ht
  let _ := ht.1
  change ‖∫ x, ‖weightedCells N (ρ t) v x‖ ∂spreadVol‖ ≤ ‖v‖ * (ρ t).real univ
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact spatial_weighted_bound ht.2 N v

lemma SliceFamily.grid_product_int (h : SliceFamily T ρ) (N : ℕ)
    (v : ℝ →ᵇ ℝ) (f : ST →ᵇ ℝ) :
    Integrable (fun z ↦ cellGrid N ρ v z * f z) (spreadRect T) :=
  (h.grid_int N v).mul_bdd f.continuous.aestronglyMeasurable
    (ae_of_all _ f.norm_coe_le_norm)

theorem SliceFamily.grid_weak (h : SliceFamily T ρ) (v : ℝ →ᵇ ℝ) (f : ST →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ z, cellGrid N ρ v z * f z ∂spreadRect T) atTop
      (𝓝 (∫ t, ∫ u, v u * f (t,u) ∂ρ t ∂timeVol T)) := by
  let E (N : ℕ) (t : ℝ) :=
    ∫ y, weightedCells N (ρ t) v y * f (t,y) ∂spreadVol
  have hl : Tendsto (fun N ↦ ∫ t, E N t ∂timeVol T) atTop
      (𝓝 (∫ t, ∫ u, v u * f (t,u) ∂ρ t ∂timeVol T)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun t ↦ ‖f‖ * (‖v‖ * (ρ t).real univ))
      (fun n ↦ (h.grid_product_int n v f).integral_prod_left.1)
      ((h.total.const_mul ‖v‖).const_mul ‖f‖) ?_ ?_
    · intro N
      filter_upwards [h.support] with t ht
      let _ := ht.1
      have h1 : Integrable (weightedCells N (ρ t) v) spreadVol := steps_int _ _
      have h2 : Integrable (fun y ↦ weightedCells N (ρ t) v y * f (t,y)) spreadVol :=
        h1.mul_bdd (fixTime f t).continuous.aestronglyMeasurable
          (ae_of_all _ (fun y ↦ f.norm_coe_le_norm (t,y)))
      apply (norm_integral_le_integral_norm (μ := spreadVol) _).trans
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (spatial_weighted_bound ht.2 N v) (norm_nonneg f))
      rw [← integral_const_mul]
      apply integral_mono h2.norm (h1.norm.const_mul _)
      intro y
      change ‖weightedCells N (ρ t) v y * f (t,y)‖ ≤ ‖f‖ * ‖weightedCells N (ρ t) v y‖
      rw [norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)
    · filter_upwards [h.support] with t ht
      let _ := ht.1
      exact weightedCells_weak ht.2 v (fixTime f t)
  exact hl.congr fun N ↦ (integral_prod _ (h.grid_product_int N v f)).symm

end LSV.BernsteinGrid
