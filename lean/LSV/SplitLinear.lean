module

public import LSV.SplitField

@[expose] public section

/-!
# §5. Linear forward system with time-integrable rates
-/
noncomputable section
open MeasureTheory Filter Set
namespace LSV.Split
variable {κ : Type*} [Fintype κ] {D : ℝ → κ → κ → ℝ} {s b : ℝ}

def action (D : ℝ → κ → κ → ℝ) (t : ℝ) (n : κ → ℝ) (k : κ) := ∑ l, D t k l * n l

lemma action_int (h : coInt D s b) (n : κ → ℝ) :
    IntegrableOn (fun t ↦ action D t n) (Icc s b) :=
  integrable_pi_iff.mpr fun k ↦ integrable_finsetSum _ fun l _ ↦ (h k l).mul_const _

lemma action_norm (D : ℝ → κ → κ → ℝ) (t : ℝ) (n m : κ → ℝ) :
    ‖action D t n - action D t m‖ ≤ matrixNorm (D t) * ‖n-m‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (matrixNorm_nonneg _) (norm_nonneg _))).mpr
    fun k ↦ ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (rowNorm_le (D t) k) (norm_nonneg _))
  simp only [Pi.sub_apply, Real.norm_eq_abs,action,← Finset.sum_sub_distrib,rowNorm,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (n-m) l) (abs_nonneg _)

theorem linear_field (hs : s ≤ b) (h : coInt D s b) :
    ODE.IsCaratheodoryLipschitzOn (action D) s b (fun t ↦ matrixNorm (D t)) :=
  ⟨hs, matrix_integrable h, Eventually.of_forall (fun _ ↦ matrixNorm_nonneg _),
    fun x ↦ (action_int h x).aestronglyMeasurable, action_int h 0,
    Eventually.of_forall (action_norm D)⟩

def Forward (D : ℝ → κ → κ → ℝ) (s b : ℝ) (m : κ → ℝ) (n : ℝ → κ → ℝ) :=
  ContinuousOn n (Icc s b) ∧ ∀ t ∈ Icc s b, n t = m + ∫ r in s..t, action D r (n r)

theorem forward_of_AC (hs : s ≤ b) (h : coInt D s b) {n : ℝ → κ → ℝ}
    (hn : AbsolutelyContinuousOnInterval n s b)
    (hd : ∀ᵐ t ∂volume.restrict (Icc s b), HasDerivAt n (action D t (n t)) t) :
    Forward D s b (n s) n := by
  have hc := hn.continuousOn.mono Icc_subset_uIcc
  exact ⟨hc, (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hs ((linear_field hs h).integrableOn_comp hc)).mp ⟨hn,hd⟩⟩

theorem linear_unique (hs : s ≤ b) (h : coInt D s b) {m : κ → ℝ} {n n' : ℝ → κ → ℝ}
    (hn : Forward D s b m n) (hn' : Forward D s b m n') :
    EqOn n n' (Icc s b) :=
  let L := linear_field hs h
  (L.eqOn_forwardSol_of_eq_add_intervalIntegral hn.1 hn.2).trans
    (L.eqOn_forwardSol_of_eq_add_intervalIntegral hn'.1 hn'.2).symm

end LSV.Split
