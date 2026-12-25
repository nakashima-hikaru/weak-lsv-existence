module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # §5. Two scalar absolute-continuity facts used to remove the cutoff -/
noncomputable section
open MeasureTheory Filter Set Topology
namespace LSV.Split

variable {a b : ℝ} {f : ℝ → ℝ}

lemma restrict_ac (hf : AbsolutelyContinuousOnInterval f a b) {t : ℝ}
    (ht : t ∈ Icc a b) : AbsolutelyContinuousOnInterval f a t :=
  hf.mono (by rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]; exact Icc_subset_Icc_right ht.2)

lemma decrease (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), deriv f t ≤ 0) :
    ∀ t ∈ Icc a b, f t ≤ f a := by
  intro t ht
  rw [← sub_nonpos, ← (restrict_ac hf ht).integral_deriv_eq_sub,
      intervalIntegral.integral_of_le ht.1]
  exact integral_nonpos_of_ae (ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hd)

lemma ac_equal {g : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) (h0 : f a = g a)
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), ∃ u : ℝ,
      HasDerivAt f u t ∧ HasDerivAt g u t) : EqOn f g (Icc a b) := by
  have hl := decrease (hf.sub hg) (by
    filter_upwards [hd] with s hs
    obtain ⟨u,hf',hg'⟩ := hs
    rw [(hf'.sub hg').deriv, sub_self])
  have hr := decrease (hg.sub hf) (by
    filter_upwards [hd] with s hs
    obtain ⟨u,hf',hg'⟩ := hs
    rw [(hg'.sub hf').deriv, sub_self])
  intro t ht
  have h := hl t ht
  have h' := hr t ht
  simp only [Pi.sub_apply, h0, sub_self, sub_nonpos] at h h'
  exact h.antisymm h'

/-- The square of the negative part cannot increase. No differentiability
of the clipping function at zero is asserted. -/
theorem nonnegative (hf : AbsolutelyContinuousOnInterval f a b) (ha : 0 ≤ f a)
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), ∃ u : ℝ,
      HasDerivAt f u t ∧ (f t < 0 → 0 ≤ u)) :
    ∀ t ∈ Icc a b, 0 ≤ f t := by
  let g := fun t ↦ min (f t) 0
  have hg : AbsolutelyContinuousOnInterval g a b :=
    (LipschitzWith.id.min_const (0:ℝ)).comp_absolutelyContinuousOnInterval hf
  have h := decrease (hg.fun_mul hg) (by
    filter_upwards [hd, ae_restrict_of_ae hg.ae_differentiableAt,
      ae_restrict_mem measurableSet_Icc] with t ht hgt ht'
    obtain ⟨u,hf',hu⟩ := ht
    have hgt' := (hgt (Icc_subset_uIcc ht')).hasDerivAt
    rw [(hgt'.fun_mul hgt').deriv]
    by_cases he : f t < 0
    · have heq : g =ᶠ[𝓝 t] f :=
        (hf'.continuousAt.eventually_lt continuousAt_const he).mono fun s hs ↦ min_eq_left hs.le
      rw [heq.deriv_eq, hf'.deriv]
      have hn : g t ≤ 0 := min_le_right _ _
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hu he) hn)
        (mul_nonpos_of_nonpos_of_nonneg hn (hu he))
    · simp only [g,min_eq_right (le_of_not_gt he),mul_zero,zero_mul,add_zero,le_refl])
  intro t ht
  have ht' := h t ht
  simp only [g,min_eq_right ha,mul_zero] at ht'
  by_contra! he
  rw [min_eq_left he.le] at ht'
  exact ht'.not_gt (mul_pos_of_neg_of_neg he he)

lemma ac_finsetSum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (h : ∀ i, AbsolutelyContinuousOnInterval (g i) a b) :
    AbsolutelyContinuousOnInterval (fun x ↦ ∑ i ∈ s, g i x) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i).add ih

lemma ac_cell {κ ι : Type*} [Fintype κ] [Fintype ι] {n : ℝ → κ → ι → ℝ}
    (hn : AbsolutelyContinuousOnInterval n a b) (k : κ) (i : ι) :
    AbsolutelyContinuousOnInterval (fun t ↦ n t k i) a b := by
  have h : LipschitzWith 1 (fun x : κ → ι → ℝ ↦ x k i) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
    exact (norm_le_pi_norm ((x-y) k) i).trans (norm_le_pi_norm (x-y) k)
  exact h.comp_absolutelyContinuousOnInterval hn

end LSV.Split
