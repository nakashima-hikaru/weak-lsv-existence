module

public import Lane_Product.CenteredErrors

@[expose] public section

/-!
# Spatial derivative of a path CDF, including atoms.

On a coarse interval the weight is independent of time, so it is
absorbed in the finite path measure P. The formula holds for every
interval (a,b], with no density assumption and no exceptional endpoints.
-/
noncomputable section
open MeasureTheory Filter Set
namespace LSV.ProductMeasure
open Forward

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {X : ℝ × Ω → ℝ} {u h : ℝ} {k j : ℝ → ℝ}

def pathCDF (P : Measure Ω) (X : ℝ × Ω → ℝ) (v : Point) : ℝ :=
  ∫ w, if X (v.1,w) ≤ v.2 then (1 : ℝ) else 0 ∂P

theorem cdf_row (P : Measure Ω) [IsFiniteMeasure P] (hX : Measurable X) (v : Point) :
    UnitRow (fun w => if X (v.1,w) ≤ v.2 then (1 : ℝ) else 0) := by
  refine ⟨Measurable.ite (measurableSet_le (hX.comp (measurable_const.prodMk measurable_id))
    measurable_const) measurable_const measurable_const, ?_⟩
  intro w
  split <;> simp

theorem cdf_measurable (hX : Measurable X) : Measurable (pathCDF P X) := by
  have hm : Measurable (fun v : Point × Ω =>
      if X (v.1.1,v.2) ≤ v.1.2 then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_le (hX.comp (measurable_fst.fst.prodMk measurable_snd))
      measurable_fst.snd) measurable_const measurable_const
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := P)).measurable

theorem pathCumulative (hX : Measurable X) : Cumulative (pathCDF P X) := by
  refine ⟨cdf_measurable hX, ⟨P.real univ, ?_⟩, ?_⟩
  · intro v
    unfold pathCDF
    have hc := cdf_row P hX v
    rw [abs_of_nonneg (integral_nonneg (fun w => (hc.bound w).1))]
    simpa using (integral_mono (hc.integrable (Λ := P)) (integrable_const (1:ℝ))
      (fun w => (hc.bound w).2))
  · intro t y y' h
    apply integral_mono (μ := P) (cdf_row P hX (t,y)).integrable
      (cdf_row P hX (t,y')).integrable
    intro w
    simp only
    split_ifs <;> norm_num
    linarith

theorem tail_test (hkj : Probe u h k j) (hh : 0 < h) (x : ℝ) :
    (∫ y in Icc (u-h) (u+h), (if x ≤ y then (1:ℝ) else 0) * j y) = - k x := by
  have hfun : (fun y => (if x ≤ y then (1:ℝ) else 0) * j y) = (Ici x).indicator j := by
    funext y
    by_cases hx : x ≤ y <;> simp [hx]
  have hset : Icc (u-h) (u+h) ∩ Ici x = Icc (max (u-h) x) (u+h) := by
    ext y
    simp only [mem_inter_iff, mem_Icc, mem_Ici, max_le_iff]
    tauto
  rw [hfun,setIntegral_indicator measurableSet_Ici,hset]
  have hL : k (u-h) = 0 := (hkj.support _ (by
    rw [sub_right_comm,sub_self,zero_sub,abs_neg]; exact le_abs_self _)).1
  have hR : k (u+h) = 0 := (hkj.support _ (by
    rw [add_sub_cancel_left]; exact le_abs_self _)).1
  by_cases hx : x ≤ u+h
  · have hm : max (u-h) x ≤ u+h := max_le (by linarith) hx
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hm,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := k) (fun y _ => hkj.derivative y) (hkj.cont.intervalIntegrable _ _),
      hR, zero_sub]
    by_cases hl : u-h ≤ x
    · rw [max_eq_right hl]
    · rw [max_eq_left (not_le.mp hl).le,hL,(hkj.support x (by
        rw [abs_of_nonpos (by linarith : x-u ≤ 0)]; linarith)).1]
  · have he : u+h < max (u-h) x := (not_le.mp hx).trans_le (le_max_right _ _)
    rw [Icc_eq_empty_of_lt he,setIntegral_empty,
      (hkj.support x ((by linarith : h ≤ x-u).trans (le_abs_self _))).1,neg_zero]

theorem cdf_derivative_at (P : Measure Ω) [IsFiniteMeasure P] (hX : Measurable X)
    (hkj : Probe u h k j) (hh : 0 < h) (t : ℝ) :
    (∫ y in Icc (u-h) (u+h), pathCDF P X (t,y) * j y) = -∫ w, k (X (t,w)) ∂P := by
  let F (y : ℝ) (w : Ω) := (if X (t,w) ≤ y then (1:ℝ) else 0) * j y
  let M := volume.restrict (Icc (u-h) (u+h))
  have hI : Integrable (Function.uncurry F) (M.prod P) := by
    have hm : MeasurableSet {v : ℝ × Ω | X (t,v.2) ≤ v.1} :=
      measurableSet_le (hX.comp (measurable_const.prodMk measurable_snd)) measurable_fst
    have hi : Integrable j M := hkj.cont.integrableOn_Icc
    apply ((hi.comp_fst P).indicator hm).congr
    apply Eventually.of_forall
    intro v
    by_cases hx : X (t,v.2) ≤ v.1 <;> simp [F, Function.uncurry, hx]
  calc
    _ = ∫ y, ∫ w, F y w ∂P ∂M := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro y
        exact (integral_mul_const (j y)
          (fun w => if X (t,w) ≤ y then (1:ℝ) else 0)).symm
    _ = ∫ w, ∫ y, F y w ∂M ∂P := integral_integral_swap hI
    _ = _ := by
        rw [← integral_neg]
        exact integral_congr_ae (Eventually.of_forall fun w => tail_test hkj hh (X (t,w)))

/-- Restriction of the weighted occupation measure to a time strip. -/
def strip (a b : ℝ) : Set Point := Ioc a b ×ˢ univ

def occupation (P : Measure Ω) (X : ℝ × Ω → ℝ) (a b : ℝ) : Measure Point :=
  ((volume.restrict (Ioc a b)).prod P).map (fun z => (z.1,X z))

theorem cdf_derivative (hX : Measurable X) {ν : Measure Point} {v : Point} {s : ℝ}
    (hocc : ν.restrict (strip v.1 s) = occupation P X v.1 s) (hh : 0 < h) :
    DerivativeTest (pathCDF P X) ν v s h := by
  intro k j hkj
  have hr : (∫ z in rect v s h, pathCDF P X z * j z.2) =
      -(∫ t in Ioc v.1 s, ∫ w, k (X (t,w)) ∂P) := by
    have hi : IntegrableOn (fun z => pathCDF P X z * j z.2) (rect v s h) :=
      (pathCumulative hX).mul (slice_int hkj.cont)
    erw [rect,setIntegral_prod _ hi,← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun t => cdf_derivative_at P hX hkj hh t)
  rw [hr, neg_neg]
  let A := strip v.1 s
  have ht : (∫ z in rect v s h, k z.2 ∂ν) = ∫ z, k z.2 ∂ν.restrict A := by
    have hs : rect v s h ⊆ A := fun _ hx => ⟨hx.1,mem_univ _⟩
    have he : (ν.restrict A).restrict (rect v s h) = ν.restrict (rect v s h) :=
      Measure.restrict_restrict_of_subset hs
    rw [← he]
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [ae_restrict_mem (show MeasurableSet A from
      measurableSet_Ioc.prod MeasurableSet.univ)] with z hz hn
    exact (hkj.support z.2 (le_of_not_ge fun hle =>
      hn ⟨hz.1,⟨by linarith [(abs_le.mp hle).1],by linarith [(abs_le.mp hle).2]⟩⟩)).1
  erw [ht,show ν.restrict A = occupation P X v.1 s from hocc, occupation,
    integral_map (measurable_fst.prodMk hX).aemeasurable
      (hkj.continuous.measurable.comp measurable_snd).aestronglyMeasurable]
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (v.2-h) (v.2+h)) hkj.continuous.continuousOn
  apply integral_prod
  apply Integrable.of_bound (hkj.continuous.measurable.comp hX).aestronglyMeasurable (max B 0)
  apply Eventually.of_forall
  intro z
  by_cases hy : |X z-v.2| ≤ h
  · exact (hB (X z) ⟨by linarith [(abs_le.mp hy).1],
      by linarith [(abs_le.mp hy).2]⟩).trans (le_max_left _ _)
  · rw [Function.comp_apply,(hkj.support _ (not_le.mp hy).le).1,norm_zero]
    exact le_max_right _ _

end LSV.ProductMeasure
