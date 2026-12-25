module

public import Lane_Flux.FluxCells

@[expose] public section

/-!
# §5. The actual spread-cell product and root-energy estimates
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace LSV.BernsteinGrid

def hGrid (N : ℕ) (L : ℝ → Measure ℝ) (z : ST) :=
  steps N (H (L z.1) N) z.2

def fGrid (N : ℕ) (L : ℝ → Measure ℝ) (z : ST) :=
  steps N (F (L z.1) N) z.2

lemma steps_mul (N : ℕ) (v w : ℕ → ℝ) (x : ℝ) :
    steps N v x * steps N w x = steps N (fun k ↦ v k*w k) x := by
  by_cases h : ∃ k ≤ N, x ∈ cell N k
  · obtain ⟨k,hk,hx⟩ := h
    rw [steps_eq _ hk hx, steps_eq _ hk hx, steps_eq _ hk hx]
  · push Not at h
    simp only [steps_zero _ h, zero_mul]

variable {T : ℝ} {q : ℝ → ProbabilityMeasure ℝ} {w : ST → ℝ} {L : ℝ → Measure ℝ}

lemma qGrid_meas (hq : Measurable q)
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (N : ℕ) : Measurable (qGrid N q) := by
  rw [qGrid_eq]
  exact (reference_family hq hs).grid_meas _ _

lemma SliceFamily.hGrid_meas (h : SliceFamily T L) (N : ℕ) : Measurable (hGrid N L) :=
  timeSteps_meas (v := fun k t ↦ H (L t) N k) fun k ↦
    measurable_const.mul (h.moments N k)

lemma SliceFamily.fGrid_meas (h : SliceFamily T L) (N : ℕ) : Measurable (fGrid N L) :=
  timeSteps_meas (v := fun k t ↦ F (L t) N k) fun k ↦
    measurable_const.mul (measurable_const.mul (h.moments N k))

lemma grid_energy_at (q : ℝ → ProbabilityMeasure ℝ) (L : ℝ → Measure ℝ)
    {N : ℕ} (hN : 0 < N) (t : ℝ) :
    (∫ y, qGrid N q (t,y) * fGrid N L (t,y) ∂spreadVol) =
      energyG (nodes q N) (fun s ↦ F (L s) N) N t := by
  simp only [qGrid, spreadMass, fGrid, steps_mul, steps_integral hN,energyG,nodes]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hN.ne'), one_mul]

lemma grid_energy_int_at (q : ℝ → ProbabilityMeasure ℝ) (L : ℝ → Measure ℝ)
    (N : ℕ) (t : ℝ) :
    Integrable (fun y ↦ qGrid N q (t,y) * fGrid N L (t,y)) spreadVol := by
  simp only [qGrid,spreadMass,fGrid,steps_mul]
  exact steps_int _ _

lemma gridCS_cells {hq : Measurable q}
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w (occ T q hq))
    {N : ℕ} (hN : 0 < N) :
    ∀ᵐ t ∂timeVol T, ∀ y, rootGrid N q w (t,y)^2 ≤
      qGrid N q (t,y) * fGrid N (spatialL q w) (t,y) := by
  filter_upwards [occ_slice hi,ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht ht'
  intro y
  simp only [rootGrid, cellGrid, weightedCells, qGrid, spreadMass, fGrid]
  by_cases h : ∃ k ≤ N, y ∈ cell N k
  · obtain ⟨k,hk,hy⟩ := h
    rw [steps_eq _ hk hy, steps_eq _ hk hy, steps_eq _ hk hy,mul_left_comm]
    exact gridCS (hs t (Ioc_subset_Icc_self ht')) (slice_meas hm t)
      (fun u ↦ hw (t,u)) ht hN hk
  · push Not at h
    simp [steps_zero _ h]

theorem gridEnergyBound_cells {hq : Measurable q} (hT : 0 ≤ T)
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w (occ T q hq))
    (hfp : WeakFP T q (spatialL q w)) {N : ℕ} (hN : 2 ≤ N) :
    Integrable (fun z ↦ qGrid N q z * fGrid N (spatialL q w) z) (spreadRect T) ∧
    (∫ z, qGrid N q z * fGrid N (spatialL q w) z ∂spreadRect T) ≤ energyCap T q w := by
  obtain ⟨hI,hB⟩ := reference_weighted_energy hT hs hm hw hi hfp hN
  have hn : 0 < N := by omega
  have hm' := (qGrid_meas hq hs N).mul ((spatialL_family hs hm hw hi).fGrid_meas N)
  have hi' : Integrable (fun z ↦ qGrid N q z * fGrid N (spatialL q w) z) (spreadRect T) := by
    apply (integrable_prod_iff hm'.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (grid_energy_int_at _ _ _), hI.congr ?_⟩
    filter_upwards [gridCS_cells hs hm hw hi hn] with t ht
    rw [← grid_energy_at _ _ hn]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    exact (Real.norm_of_nonneg ((sq_nonneg _).trans (ht y))).symm
  refine ⟨hi',?_⟩
  rw [integral_prod _ hi']
  simp only [grid_energy_at _ _ hn]
  exact hB

theorem rootGrid_energy {hq : Measurable q} (hT : 0 ≤ T)
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w (occ T q hq))
    (hfp : WeakFP T q (spatialL q w)) {N : ℕ} (hN : 2 ≤ N) :
    MemLp (rootGrid N q w) 2 (spreadRect T) ∧
    (∫ z, rootGrid N q w z ^ 2 ∂spreadRect T) ≤ energyCap T q w := by
  obtain ⟨hI,hB⟩ := gridEnergyBound_cells hT hs hm hw hi hfp hN
  have hf := spatialL_family hs hm.sqrt (fun _ ↦ Real.sqrt_nonneg _) (sqrt_integrable hi hw)
  have hr : Measurable (rootGrid N q w) := hf.grid_meas N _
  have hle : ∀ᵐ z ∂spreadRect T, rootGrid N q w z ^ 2 ≤
      qGrid N q z * fGrid N (spatialL q w) z := by
    have h := gridCS_cells hs hm hw hi (by omega : 0 < N)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with z hz
    exact hz z.2
  have hsq : Integrable (fun z ↦ rootGrid N q w z ^ 2) (spreadRect T) := by
    apply hI.mono' (hr.pow_const 2).aestronglyMeasurable
    filter_upwards [hle] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hz
  exact ⟨(memLp_two_iff_integrable_sq hr.aestronglyMeasurable).mpr hsq,
    (integral_mono_ae hsq hI hle).trans hB⟩

end LSV.BernsteinGrid
