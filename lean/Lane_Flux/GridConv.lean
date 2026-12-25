module

public import Lane_Flux.MinProduct

@[expose] public section

/-!
# §5, equation gridconv. All three L¹ limits with the actual cell functions

The only model inputs here are the open-interval support of q, measurable
nonnegative integrable w, and the original reference weak equation. There
is no assumption of spatial absolute continuity of q or strong convergence
of Q_h itself.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace LSV.BernsteinGrid

variable {T : ℝ} {q : ℝ → ProbabilityMeasure ℝ} {w : ST → ℝ}

lemma SliceFamily.hGrid_int {L : ℝ → Measure ℝ} (h : SliceFamily T L)
    {N : ℕ} (hN : 0 < N) : Integrable (hGrid N L) (spreadRect T) := by
  rw [hGrid_cells hN]
  exact h.grid_int N hCoeff

lemma SliceFamily.fGrid_int {L : ℝ → Measure ℝ} (h : SliceFamily T L)
    {N : ℕ} (hN : 0 < N) : Integrable (fGrid N L) (spreadRect T) := by
  rw [fGrid_cells hN]
  exact h.grid_int N fCoeff

lemma hGrid_int {hq : Measurable q}
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w (occ T q hq))
    {N : ℕ} (hN : 0 < N) :
    Integrable (hGrid N (spatialL q w)) (spreadRect T) :=
  (spatialL_family hs hm hw hi).hGrid_int hN

lemma fGrid_int {hq : Measurable q}
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w (occ T q hq))
    {N : ℕ} (hN : 0 < N) :
    Integrable (fGrid N (spatialL q w)) (spreadRect T) :=
  (spatialL_family hs hm hw hi).fGrid_int hN

theorem hGrid_limit {hq : Measurable q} (hT : 0 ≤ T)
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w (occ T q hq))
    (hfp : WeakFP T q (spatialL q w)) :
    Tendsto (fun N ↦ ∫ z, |hGrid N (spatialL q w) z -
      gridDensity (occ T q hq) (spreadRect T) w hCoeff z| ∂spreadRect T)
      atTop (𝓝 0) := by
  have hd := fluxdensities hT hs hm hw hi hfp
  apply (gridRate_convergence hs hm hw hi hd hCoeff).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  rw [hGrid_cells hN]

theorem fGrid_limit {hq : Measurable q} (hT : 0 ≤ T)
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w (occ T q hq))
    (hfp : WeakFP T q (spatialL q w)) :
    Tendsto (fun N ↦ ∫ z, |fGrid N (spatialL q w) z -
      gridDensity (occ T q hq) (spreadRect T) w fCoeff z| ∂spreadRect T)
      atTop (𝓝 0) := by
  have hd := fluxdensities hT hs hm hw hi hfp
  apply (gridRate_convergence hs hm hw hi hd fCoeff).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  rw [fGrid_cells hN]

lemma density_project_limit (hq : Measurable q)
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1) :
    let Q := rootDensity (occ T q hq) (spreadRect T)
    Tendsto (fun N ↦ ∫ z, |timeProject N Q z - Q z| ∂spreadRect T)
      atTop (𝓝 0) := by
  let Q := rootDensity (occ T q hq) (spreadRect T)
  have hg : Integrable Q (rectVol T) :=
    (density_integrable _ _).mono_measure (rectVol_le_spread T)
  have he : timeExtend Q =ᵐ[spreadRect T] Q := self_extend
    (density_self_extend ((occ_support hq hs).mono fun _ h ↦ Ioo_subset_Icc_self h))
  refine (bernsteinL1 (rootDensity_meas _ _) hg).congr fun N ↦ integral_congr_ae ?_
  filter_upwards [he] with z hz
  rw [hz]

theorem truncGrid_limit {hq : Measurable q} (hT : 0 ≤ T)
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w (occ T q hq))
    (hfp : WeakFP T q (spatialL q w)) :
    let qF := productDensity (occ T q hq) (spreadRect T) w
    Tendsto (fun N ↦ ∫ z, |min (qGrid N q z * fGrid N (spatialL q w) z) (qF z) - qF z|
      ∂spreadRect T) atTop (𝓝 0) := by
  let π := occ T q hq
  let μ := spreadRect T
  let Q := rootDensity π μ
  have hd := fluxdensities hT hs hm hw hi hfp
  have hf := spatialL_family hs hm hw hi
  refine min_product_L1 (a := fun N ↦ qGrid N q) (b := fun N ↦ fGrid N (spatialL q w))
    (u := fun N ↦ timeProject N Q)
    (rootDensity_meas π μ) (gridDensity_meas π μ hm fCoeff)
    (density_nonneg _ _) (gridDensity_nn π μ hw fCoeff_nonneg)
    hd.integrable ?_ (density_project_limit hq hs) (fGrid_limit hT hs hm hw hi hfp)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hQ := density_integrable π μ
  have hiQ := timeProject_int (rootDensity_meas π μ)
    (hQ.mono_measure (rectVol_le_spread T)) N
  exact ⟨qGrid_meas hq hs N, hf.fGrid_meas N,
    (Filter.Eventually.and (qGrid_dominates hq hs N) (hf.fGrid_nn hN)).mono
      (fun z hz ↦ ⟨timeProject_nn (density_nonneg π μ) N z,hz⟩),
    (hiQ.sub hQ).abs,((hf.fGrid_int hN).sub (gridDensity_int hm hw hi fCoeff)).abs⟩

theorem gridconv {hq : Measurable q} (hT : 0 ≤ T)
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w (occ T q hq))
    (hfp : WeakFP T q (spatialL q w)) :
    let π := occ T q hq
    let μ := spreadRect T
    let L := spatialL q w
    let H₀ := gridDensity π μ w hCoeff
    let F₀ := gridDensity π μ w fCoeff
    let QF := productDensity π μ w
    Tendsto (fun N ↦ ∫ z, |hGrid N L z - H₀ z| ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun N ↦ ∫ z, |fGrid N L z - F₀ z| ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun N ↦ ∫ z, |min (qGrid N q z * fGrid N L z) (QF z) - QF z| ∂μ)
      atTop (𝓝 0) :=
  ⟨hGrid_limit hT hs hm hw hi hfp, fGrid_limit hT hs hm hw hi hfp,
    truncGrid_limit hT hs hm hw hi hfp⟩

end LSV.BernsteinGrid
