module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# §5. Equation (split), the exact positive-part modification

The state at a *single* price node is a vector indexed by labels.
No simplex is imposed on the argument of the auxiliary vector field.
The first label `first` absorbs the shortfall of the denominator.
-/

noncomputable section
open Set
namespace LSV.Split
variable {ι : Type*} [Fintype ι]

structure Labels (ι : Type*) where
  v : ι → ℝ
  first : ι
  c : ℝ
  pos : ∀ i, 0 < v i
  cp : 0 < c

namespace Labels
variable (r : Labels ι)

def x (n : ι → ℝ) (i : ι) := r.v i * max (n i) 0

def z (n : ι → ℝ) := ∑ i, r.x n i

def den (n : ι → ℝ) := max r.c (r.z n)

open scoped Classical in
def extra (n : ι → ℝ) (i : ι) := if i = r.first then max (r.c - r.z n) 0 else 0

def num (n : ι → ℝ) (i : ι) := r.x n i + r.extra n i

def frac (n : ι → ℝ) (i : ι) := r.num n i / r.den n

lemma den_pos (n : ι → ℝ) : 0 < r.den n := r.cp.trans_le (le_max_left _ _)

omit [Fintype ι] in
lemma x_nonneg (n : ι → ℝ) (i : ι) : 0 ≤ r.x n i :=
  mul_nonneg (r.pos _).le (le_max_right _ _)

lemma num_nonneg (n : ι → ℝ) (i : ι) : 0 ≤ r.num n i := by
  refine add_nonneg (r.x_nonneg _ _) ?_
  unfold extra
  split
  · exact le_max_right _ _
  · exact le_rfl

lemma sum_num (n : ι → ℝ) : ∑ i, r.num n i = r.den n := by
  classical
  simp only [num, extra, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, den]
  change r.z n + max (r.c - r.z n) 0 = max r.c (r.z n)
  rcases le_total r.c (r.z n) with h|h
  · rw [max_eq_right h,max_eq_right (sub_nonpos.mpr h),add_zero]
  · rw [max_eq_left h,max_eq_left (sub_nonneg.mpr h)]
    ring

lemma sum_frac (n : ι → ℝ) : ∑ i, r.frac n i = 1 := by
  unfold frac
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul,r.sum_num,mul_inv_cancel₀ (r.den_pos _).ne']

lemma frac_01 (n : ι → ℝ) (i : ι) : r.frac n i ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (r.num_nonneg n i) (r.den_pos n).le,
    (div_le_one (r.den_pos n)).mpr ?_⟩
  calc r.num n i ≤ ∑ l, r.num n l :=
         Finset.single_le_sum (f := r.num n) (fun l _ ↦ r.num_nonneg n l) (Finset.mem_univ i)
       _ = r.den n := r.sum_num n

def V := ∑ i, r.v i

def lip := 3 * r.V / r.c

lemma v_le (i : ι) : r.v i ≤ r.V :=
  Finset.single_le_sum (f := r.v) (fun l _ ↦ (r.pos l).le) (Finset.mem_univ i)

lemma V_pos : 0 < r.V := (r.pos r.first).trans_le (r.v_le r.first)

lemma lip_pos : 0 < r.lip := div_pos (mul_pos (by norm_num) r.V_pos) r.cp

lemma x_diff (n m : ι → ℝ) (i : ι) : |r.x n i - r.x m i| ≤ r.v i * ‖n-m‖ := by
  rw [x,x,← mul_sub,abs_mul,abs_of_pos (r.pos _)]
  refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_max _ _ _ _).trans ?_) (r.pos _).le
  rw [sub_self,abs_zero,max_eq_left (abs_nonneg _)]
  exact norm_le_pi_norm (n - m) i

lemma z_diff (n m : ι → ℝ) : |r.z n - r.z m| ≤ r.V * ‖n-m‖ := by
  rw [z,z,← Finset.sum_sub_distrib,V,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ r.x_diff n m i)

lemma den_diff (n m : ι → ℝ) : |r.den n - r.den m| ≤ r.V * ‖n-m‖ := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  exact r.z_diff n m

lemma extra_diff (n m : ι → ℝ) (i : ι) : |r.extra n i - r.extra m i| ≤ r.V * ‖n-m‖ := by
  unfold extra
  split
  · refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _),
      show r.c - r.z n - (r.c - r.z m) = -(r.z n - r.z m) by ring, abs_neg]
    exact r.z_diff n m
  · rw [sub_self,abs_zero]
    exact mul_nonneg r.V_pos.le (norm_nonneg _)

lemma frac_lipschitz (n m : ι → ℝ) (i : ι) :
    |r.frac n i - r.frac m i| ≤ r.lip * ‖n-m‖ := by
  have he : r.den n * (r.frac n i - r.frac m i) =
      r.x n i - r.x m i + (r.extra n i - r.extra m i) -
      r.frac m i * (r.den n - r.den m) := by
    have h (b) : r.den b * r.frac b i = r.x b i + r.extra b i := by
      rw [frac, mul_div_cancel₀ _ (r.den_pos b).ne']
      rfl
    linear_combination h n - h m
  rw [lip, div_mul_eq_mul_div, le_div_iff₀ r.cp, mul_comm]
  refine (mul_le_mul_of_nonneg_right (le_max_left r.c (r.z n)) (abs_nonneg _)).trans ?_
  change r.den n * |r.frac n i - r.frac m i| ≤ _
  rw [← abs_of_pos (r.den_pos n), ← abs_mul,he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (r.frac_01 m i).1]
  have hx := (r.x_diff n m i).trans (mul_le_mul_of_nonneg_right (r.v_le i) (norm_nonneg _))
  have hd := mul_le_mul_of_nonneg_right (r.frac_01 m i).2 (abs_nonneg (r.den n - r.den m))
  linarith only [abs_add_le (r.x n i - r.x m i) (r.extra n i - r.extra m i),
    hx, r.extra_diff n m i, hd, r.den_diff n m]

/-- On a column with its prescribed sum, z exceeds the auxiliary
lower bound, even before nonnegativity has been established. -/
lemma cut_off {n : ι → ℝ} (hn : ∀ i, r.c ≤ r.v i * ∑ j, n j) :
    r.c ≤ r.z n := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ r.v
    (Finset.univ_nonempty_iff.mpr ⟨r.first⟩)
  refine (hn j).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact (mul_le_mul_of_nonneg_left (le_max_left (n i) 0) (r.pos j).le).trans
    (mul_le_mul_of_nonneg_right (hj i (Finset.mem_univ _)) (le_max_right _ _))

lemma frac_eq_cut {n : ι → ℝ} (h : r.c ≤ r.z n) (i : ι) :
    r.frac n i = r.x n i / r.z n := by
  simp [frac, num, den, extra, max_eq_right h, max_eq_right (sub_nonpos.mpr h)]

lemma frac_neg {n : ι → ℝ} (h : r.c ≤ r.z n) {i : ι} (hi : n i ≤ 0) :
    r.frac n i = 0 := by rw [r.frac_eq_cut h]; simp [x,max_eq_right hi]

lemma z_eq {n : ι → ℝ} (hn : 0 ≤ n) :
    r.z n = ∑ i, r.v i * n i :=
  Finset.sum_congr rfl fun i _ ↦ by rw [x, max_eq_left (show 0 ≤ n i from hn i)]

lemma frac_original {n : ι → ℝ} (h : r.c ≤ r.z n) (hn : 0 ≤ n) (i : ι) :
    r.frac n i = r.v i * n i / ∑ l, r.v l * n l := by
  rw [r.frac_eq_cut h, x, max_eq_left (show 0 ≤ n i from hn i),r.z_eq hn]

end Labels
end LSV.Split
