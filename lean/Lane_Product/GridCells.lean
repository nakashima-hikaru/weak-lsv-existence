module

public import Lane_Flux.CellEnergy
public import LSV.GridSplitEquation
public import LSV.GridProduct

@[expose] public section

/-!
# Half-cell cutoffs, summation by parts and boundary cancellation.

All statements hold on the full real line, including lower boundaries
of cells, negative prices and prices to the right of the last node.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace LSV.ProductMeasure
open BernsteinGrid

variable {N : ℕ} {t s b : ℝ} {n : ℕ → ℝ → ℝ} {J f : ℕ → ℝ}

def cumSlice (N : ℕ) (m : ℕ → ℝ) (y : ℝ) :=
  ∑ i ∈ Finset.range (N+1), if site N i + (N:ℝ)⁻¹/2 ≤ y then m i else 0

theorem cumSlice_jump (N : ℕ) (m : ℕ → ℝ) (y : ℝ) :
    cumSlice N m (y+(N:ℝ)⁻¹) - cumSlice N m y = steps N m y := by
  rw [cumSlice,cumSlice,← Finset.sum_sub_distrib,steps]
  apply Finset.sum_congr rfl
  intro i _
  have h₀ : site N i + (N:ℝ)⁻¹/2 ≤ y + (N:ℝ)⁻¹ ↔ site N i - (N:ℝ)⁻¹/2 ≤ y :=
    by constructor <;> intro <;> linarith
  simp only [indicator,cell,mem_Ico,h₀]
  have hp : 0 ≤ (N:ℝ)⁻¹ := by positivity
  split_ifs <;> grind

theorem site_step (N i : ℕ) : site N (i+1) = site N i + (N:ℝ)⁻¹ := by
  simp only [site_eq, Nat.cast_add, Nat.cast_one]
  ring

theorem cumSlice_abel (h₀ : J 0 = 0) (hN : J (N+1) = 0) (y : ℝ) :
    cumSlice N (fun i => J (i+1) - J i) y = steps N J y := by
  let T (i : ℕ) := if site N i - (N:ℝ)⁻¹/2 ≤ y then J i else 0
  have he (i : ℕ) : (if site N i + (N:ℝ)⁻¹/2 ≤ y then J (i+1)-J i else 0) =
      T (i+1) - T i + (cell N i).indicator (fun _ => J i) y := by
    have hs : site N (i+1) - (N:ℝ)⁻¹/2 = site N i + (N:ℝ)⁻¹/2 := by
      rw [site_step]; ring
    simp only [T,hs,indicator,cell,mem_Ico]
    have hp : 0 ≤ (N:ℝ)⁻¹ := by positivity
    split_ifs <;> grind
  simp only [cumSlice,he,Finset.sum_add_distrib,Finset.sum_range_sub]
  simp [T,h₀,hN,steps]

theorem steps_shift (hf : f N = 0) (y : ℝ) :
    steps N f (y-(N:ℝ)⁻¹) = steps N (prev f) y := by
  unfold steps
  rw [Finset.sum_range_succ,Finset.sum_range_succ' (fun k =>
    (cell N k).indicator (fun _ => prev f k) y)]
  have hzero : (cell N N).indicator (fun _ => f N) (y-(N:ℝ)⁻¹) = 0 := by
    simp [indicator,hf]
  have hstart : (cell N 0).indicator (fun _ => prev f 0) y = 0 := by
    simp [indicator,prev]
  rw [hzero,hstart]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hm : y-(N:ℝ)⁻¹ ∈ cell N i ↔ y ∈ cell N (i+1) := by
    simp only [cell,mem_Ico,site_step]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  by_cases h : y ∈ cell N (i+1)
  · rw [indicator_of_mem (hm.mpr h),indicator_of_mem h]; simp [prev]
  · rw [indicator_of_notMem (mt hm.mp h),indicator_of_notMem h]

theorem steps_edge (hf : f N = 0) (g : ℕ → ℝ) (y : ℝ) :
    steps N (edge N f g) y =
      (steps N f y - steps N f (y-(N:ℝ)⁻¹)) / (N:ℝ)⁻¹ + steps N g y := by
  rw [steps_shift hf]
  by_cases h : ∃ k ≤ N, y ∈ cell N k
  · obtain ⟨k,hk,hy⟩ := h
    simp only [fun v => steps_eq v hk hy,edge,div_inv_eq_mul]
    ring
  · push Not at h
    simp [fun v => steps_zero v h]

theorem cumSlice_ac (ha : ∀ i ≤ N, AbsolutelyContinuousOnInterval (n i) t s)
    (y : ℝ) :
    AbsolutelyContinuousOnInterval (fun b => cumSlice N (fun i => n i b) y) t s := by
  let a (i : ℕ) := if site N i + (N:ℝ)⁻¹/2 ≤ y then n i else fun _ => 0
  have h : (fun b => cumSlice N (fun i => n i b) y) = cumul a (N+1) := by
    funext b
    apply Finset.sum_congr rfl
    intro i _
    simp [a,ite_apply]
  rw [h]
  apply cumul_ac
  intro i hi
  unfold a
  split
  · exact ha i (Nat.le_of_lt_succ hi)
  · exact (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval

theorem cumSlice_deriv (h₀ : J 0 = 0) (hN : J (N+1) = 0)
    (hd : ∀ i ≤ N, HasDerivAt (n i) (J (i+1)-J i) b) (y : ℝ) :
    HasDerivAt (fun r => cumSlice N (fun i => n i r) y) (steps N J y) b := by
  rw [← cumSlice_abel h₀ hN]
  apply HasDerivAt.fun_sum (u := Finset.range (N+1))
    (A := fun i r => if site N i + (N:ℝ)⁻¹/2 ≤ y then n i r else 0)
    (A' := fun i => if site N i + (N:ℝ)⁻¹/2 ≤ y then J (i+1)-J i else 0)
  intro i hi
  by_cases h : site N i + (N:ℝ)⁻¹/2 ≤ y
  · simpa [h] using hd i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  · simpa [h] using (hasDerivAt_const b (0:ℝ))

end LSV.ProductMeasure
