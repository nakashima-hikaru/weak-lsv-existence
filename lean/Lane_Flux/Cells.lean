module

public import Lane_Flux.NodeLimit

@[expose] public section

/-!
# §5. The half-open cells and zero extension

The negative and positive half-cells are kept, including the full lengths
of the two endpoint cells, and the reference interval is [-1,2].
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace LSV.BernsteinGrid

abbrev spreadVol := (volume : Measure ℝ).restrict (Icc (-1:ℝ) 2)

abbrev spreadRect (T : ℝ) := (timeVol T).prod spreadVol

def cell (N k : ℕ) : Set ℝ :=
  Ico (site N k - (N:ℝ)⁻¹/2) (site N k + (N:ℝ)⁻¹/2)

def steps (N : ℕ) (v : ℕ → ℝ) (x : ℝ) :=
  ∑ k ∈ Finset.range (N+1), (cell N k).indicator (fun _ ↦ v k) x

def spreadMass (N : ℕ) (μ : Measure ℝ) :=
  steps N (fun k ↦ (N:ℝ) * mass μ N k)

lemma cell_meas (N k : ℕ) : MeasurableSet (cell N k) := measurableSet_Ico

lemma cell_near {N k : ℕ} {y : ℝ} (hy : y ∈ cell N k) :
    |y-site N k| ≤ (N:ℝ)⁻¹/2 := by
  rw [abs_sub_le_iff]
  simp only [cell,mem_Ico] at hy
  constructor <;> linarith [hy.1,hy.2]

lemma cell_subset {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    cell N k ⊆ Icc (-1:ℝ) 2 := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h2 := inv_le_one_of_one_le₀ h1
  have h3 := site_mem hN hk
  intro x hx
  have h4 := abs_sub_le_iff.mp (cell_near hx)
  constructor <;> linarith [h3.1,h3.2,h4.1,h4.2]

lemma cell_length {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    spreadVol.real (cell N k) = (N:ℝ)⁻¹ := by
  unfold spreadVol
  rw [Measure.real, Measure.restrict_apply (cell_meas N k),
      inter_eq_self_of_subset_left (cell_subset hN hk)]
  change volume.real (cell N k) = _
  rw [cell,Real.volume_real_Ico,show site N k + (N:ℝ)⁻¹/2 -
    (site N k - (N:ℝ)⁻¹/2) = (N:ℝ)⁻¹ by ring, max_eq_left (by positivity)]

lemma cell_disjoint {N k j : ℕ} (h : k < j) : Disjoint (cell N k) (cell N j) := by
  apply disjoint_left.mpr
  intro y hy hy'
  simp only [cell,mem_Ico,site_eq] at hy hy'
  have h' : (k:ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt h)
  nlinarith [hy.2,hy'.1,mul_le_mul_of_nonneg_left h' (show 0 ≤ (N:ℝ)⁻¹ by positivity)]

lemma cell_cover {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ k ≤ N, x ∈ cell N k := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  let k := ⌊(N:ℝ)*x + 1/2⌋₊
  have hf : (k:ℝ) ≤ (N:ℝ)*x + 1/2 :=
    Nat.floor_le (by have := hx.1; positivity)
  have hg : (N:ℝ)*x + 1/2 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk : (k:ℝ) < (N:ℝ) + 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hx.2 hn.le]
  refine ⟨k, Nat.le_of_lt_succ (by exact_mod_cast hk), ?_⟩
  rw [cell, mem_Ico, site]
  constructor
  · field_simp
    linarith
  · field_simp
    linarith

lemma steps_eq {N k : ℕ} (v : ℕ → ℝ) (hk : k ≤ N) {x : ℝ} (hx : x ∈ cell N k) :
    steps N v x = v k := by
  unfold steps
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)),
    indicator_of_mem hx]
  intro i _ hi
  apply indicator_of_notMem
  intro hx'
  rcases lt_or_gt_of_ne hi with h|h
  · exact disjoint_left.mp (cell_disjoint h) hx' hx
  · exact disjoint_left.mp (cell_disjoint h) hx hx'

lemma steps_zero {N : ℕ} (v : ℕ → ℝ) {x : ℝ} (hx : ∀ k ≤ N, x ∉ cell N k) :
    steps N v x = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  exact indicator_of_notMem (hx i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) _

lemma steps_int (N : ℕ) (v : ℕ → ℝ) :
    Integrable (steps N v) spreadVol :=
  integrable_finsetSum _ fun i _ ↦
    (integrable_const _).indicator (cell_meas N i)

lemma steps_meas (N : ℕ) (v : ℕ → ℝ) : Measurable (steps N v) :=
  Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator (cell_meas N k)

lemma steps_integral {N : ℕ} (hN : 0 < N) (v : ℕ → ℝ) :
    (∫ y, steps N v y ∂spreadVol) = ∑ k ∈ Finset.range (N+1), (N:ℝ)⁻¹ * v k := by
  unfold steps
  rw [integral_finsetSum _ (fun i _ ↦ (integrable_const _).indicator (cell_meas N i))]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [integral_indicator_const _ (cell_meas N i), smul_eq_mul,
    cell_length hN (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

lemma steps_dist (N : ℕ) (v w : ℕ → ℝ) (x : ℝ) :
    |steps N v x - steps N w x| = steps N (fun k ↦ |v k-w k|) x := by
  by_cases h : ∃ k ≤ N, x ∈ cell N k
  · obtain ⟨k,hk,hx⟩ := h
    rw [steps_eq _ hk hx, steps_eq _ hk hx, steps_eq _ hk hx]
  · push Not at h
    simp only [steps_zero _ h, sub_zero, abs_zero]

lemma spreadMass_integral {N : ℕ} (hN : 0 < N) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hs : ∀ᵐ u ∂μ, u ∈ Icc (0:ℝ) 1) :
    (∫ y, spreadMass N μ y ∂spreadVol) = μ.real univ := by
  rw [spreadMass,steps_integral hN, ← mass_sum hs N]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hN.ne'), one_mul]

end LSV.BernsteinGrid
