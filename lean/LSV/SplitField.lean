module

public import LSV.SplitFractions
public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

@[expose] public section

/-!
# §5. Carathéodory vector field on all signed nodal label arrays

D k l is the contribution of the l-th input node to the k-th output
node. It need not yet be the nearest-neighbour matrix. The only
requirement for the continuation argument here is L¹ time control.
-/
noncomputable section
open MeasureTheory Filter Set
namespace LSV.Split
variable {κ ι : Type*} [Fintype κ] [Fintype ι]

def rowNorm (D : κ → κ → ℝ) (k : κ) : ℝ := ∑ l, |D k l|

def matrixNorm (D : κ → κ → ℝ) : ℝ := ∑ k, rowNorm D k

lemma rowNorm_nonneg (D : κ → κ → ℝ) (k : κ) : 0 ≤ rowNorm D k :=
  Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)

lemma rowNorm_le (D : κ → κ → ℝ) (k : κ) : rowNorm D k ≤ matrixNorm D :=
  Finset.single_le_sum (f := rowNorm D) (fun _ _ ↦ rowNorm_nonneg D _) (Finset.mem_univ k)

lemma matrixNorm_nonneg (D : κ → κ → ℝ) : 0 ≤ matrixNorm D :=
  Finset.sum_nonneg (fun _ _ ↦ rowNorm_nonneg D _)

variable {D : ℝ → κ → κ → ℝ} {s b : ℝ}

def coInt (D : ℝ → κ → κ → ℝ) (s b : ℝ) :=
  ∀ k l, IntegrableOn (fun t ↦ D t k l) (Icc s b)

lemma matrix_integrable (h : coInt D s b) :
    IntegrableOn (fun t ↦ matrixNorm (D t)) (Icc s b) := by
  unfold matrixNorm rowNorm
  exact integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ (h k l).abs

namespace Labels
variable (r : Labels ι)

def field (D : ℝ → κ → κ → ℝ) (t : ℝ) (n : κ → ι → ℝ) (k : κ) (i : ι) :=
  ∑ l, D t k l * r.frac (n l) i

lemma field_sum (D : ℝ → κ → κ → ℝ) (t : ℝ) (n : κ → ι → ℝ) (k : κ) :
    ∑ i, r.field D t n k i = ∑ l, D t k l := by
  unfold field
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, r.sum_frac, mul_one]

lemma field_integrable (h : coInt D s b) (n : κ → ι → ℝ) :
    IntegrableOn (fun t ↦ r.field D t n) (Icc s b) := by
  refine integrable_pi_iff.mpr fun k ↦ integrable_pi_iff.mpr fun i ↦ ?_
  exact integrable_finsetSum _ fun l _ ↦ (h k l).mul_const _

lemma field_lipschitz (D : ℝ → κ → κ → ℝ) (t : ℝ) (n m : κ → ι → ℝ) :
    ‖r.field D t n - r.field D t m‖ ≤ matrixNorm (D t) * r.lip * ‖n-m‖ := by
  rw [mul_assoc]
  have h := mul_nonneg (matrixNorm_nonneg (D t)) (mul_nonneg r.lip_pos.le (norm_nonneg (n-m)))
  refine (pi_norm_le_iff_of_nonneg h).mpr fun k ↦
    (pi_norm_le_iff_of_nonneg h).mpr fun i ↦ ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (rowNorm_le (D t) k)
    (mul_nonneg r.lip_pos.le (norm_nonneg _)))
  simp only [Pi.sub_apply,Real.norm_eq_abs,field,← Finset.sum_sub_distrib,rowNorm,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left ((r.frac_lipschitz _ _ i).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (n-m) l) r.lip_pos.le)) (abs_nonneg _)

theorem caratheodory (hs : s ≤ b) (h : coInt D s b) :
    ODE.IsCaratheodoryLipschitzOn (r.field D) s b
      (fun t ↦ matrixNorm (D t) * r.lip) :=
  ⟨hs, (matrix_integrable h).mul_const _, Eventually.of_forall (fun _ ↦
    mul_nonneg (matrixNorm_nonneg _) r.lip_pos.le),
    fun x ↦ (r.field_integrable h x).aestronglyMeasurable, r.field_integrable h 0,
    Eventually.of_forall (r.field_lipschitz D)⟩

end Labels
end LSV.Split
