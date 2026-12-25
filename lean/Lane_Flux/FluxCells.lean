module

public import Lane_Flux.WeakCells
public import Lane_Flux.FluxRoot

@[expose] public section

/-!
# §5. Weak convergence of the reference cells and of b_h Leb

The hypotheses on a slice family are derived for the genuine spatial
measures of q and √w q, with no uniform bound on w.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace LSV.BernsteinGrid

variable {T : ℝ} {q : ℝ → ProbabilityMeasure ℝ} {w : ST → ℝ}

lemma spatialL_family {hq : Measurable q}
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w (occ T q hq)) :
    SliceFamily T (spatialL q w) := by
  refine ⟨spatialL_good hs hm hw hi, ?_, ?_⟩
  · refine (occ_aggregate hm hi).congr ?_
    filter_upwards with t
    have h := weighted_integral (μ := (q t : Measure ℝ)) (slice_meas hm t)
      (fun u ↦ hw (t,u)) (fun _ ↦ 1)
    simpa only [spatialL,integral_const,smul_eq_mul,mul_one] using h.symm
  · intro N k
    have hf : Measurable (fun x : ST ↦ w x * bin N x.2 k) :=
      hm.mul ((bin_continuous N k).measurable.comp measurable_snd)
    have hg := hf.stronglyMeasurable.integral_kernel_prod_right' (κ := refKernel q hq)
    have he (t : ℝ) : mass (spatialL q w t) N k =
        ∫ u, w (t,u) * bin N u k ∂(q t : Measure ℝ) :=
      weighted_integral (slice_meas hm t) (fun u ↦ hw (t,u)) _
    simp_rw [he]
    exact hg.measurable

lemma reference_family (hq : Measurable q)
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1) :
    SliceFamily T (fun t ↦ (q t : Measure ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with t ht
    exact ⟨inferInstance, (hs t (Ioc_subset_Icc_self ht)).mono fun _ hu ↦ Ioo_subset_Icc_self hu⟩
  · simpa only [probReal_univ] using (integrable_const (1:ℝ) (μ := timeVol T))
  · intro N k
    have hf : Measurable (fun x : ST ↦ bin N x.2 k) :=
      (bin_continuous N k).measurable.comp measurable_snd
    exact (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := refKernel q hq)).measurable

abbrev qGrid (N : ℕ) (q : ℝ → ProbabilityMeasure ℝ) (z : ST) :=
  spreadMass N (q z.1 : Measure ℝ) z.2

abbrev rootGrid (N : ℕ) (q : ℝ → ProbabilityMeasure ℝ) (w : ST → ℝ) :=
  cellGrid N (spatialL q (fun z ↦ √(w z))) rootCoeff

lemma qGrid_eq (N : ℕ) :
    qGrid N q = cellGrid N (fun t ↦ (q t : Measure ℝ)) (1 : ℝ →ᵇ ℝ) := by
  funext z
  simp [qGrid,spreadMass,cellGrid,weightedCells]

theorem qGrid_weak (hq : Measurable q)
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (f : ST →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ z, qGrid N q z * f z ∂spreadRect T) atTop
      (𝓝 (∫ z, f z ∂occ T q hq)) := by
  have h := (reference_family hq hs).grid_weak 1 f
  have hf : Integrable f (occ T q hq) := f.integrable (μ := occ T q hq)
  rw [Measure.integral_compProd hf]
  simp [cellGrid,weightedCells] at h
  exact h

theorem rootGrid_weak {hq : Measurable q}
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w (occ T q hq))
    (f : ST →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ z, rootGrid N q w z * f z ∂spreadRect T) atTop
      (𝓝 (∫ z, f z ∂rootFlux (occ T q hq) w)) := by
  have hf := spatialL_family hs hm.sqrt (fun _ ↦ Real.sqrt_nonneg _) (sqrt_integrable hi hw)
  have h := hf.grid_weak (fixTime coeffTest 0) f
  have hi' : Integrable (fun x ↦ √(w x) * (rootCoeff x.2 * f x)) (occ T q hq) :=
    (sqrt_integrable hi hw).mul_bdd (coeffTest*f).continuous.aestronglyMeasurable
      (ae_of_all _ (coeffTest*f).norm_coe_le_norm)
  have he : (∫ z, f z ∂rootFlux (occ T q hq) w) =
      ∫ t, ∫ u, rootCoeff u * f (t,u) ∂spatialL q (fun x ↦ √(w x)) t ∂timeVol T := by
    rw [rootFlux,weighted_integral (fluxWeight_meas hm) (fluxWeight_nn w)]
    simp only [fluxWeight,mul_assoc]
    rw [Measure.integral_compProd hi']
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    exact (weighted_integral (μ := (q t : Measure ℝ)) (slice_meas hm.sqrt t)
      (fun u ↦ Real.sqrt_nonneg _) (fun u ↦ rootCoeff u * f (t,u))).symm
  rw [he]
  exact h

end LSV.BernsteinGrid
