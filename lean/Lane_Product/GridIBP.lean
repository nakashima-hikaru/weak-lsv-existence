module

public import Lane_Product.GridPairs
public import LSV.GridProduct

@[expose] public section

/-!
# The integrated spatial and temporal difference formulas for §8.

Spatial translation is used on the full line and leaves the time strip
invariant. The time formula applies to AC sections, not just C¹ paths.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace LSV.ProductMeasure
open Forward

variable {S V R : Point → ℝ} {t s d a u : ℝ} {k j : ℝ → ℝ}

def stripTest (t s : ℝ) (V : Point → ℝ) (k : ℝ → ℝ) :=
  ∫ x in strip t s, k x.2 * V x

def backDiff (d : ℝ) (V : Point → ℝ) (x : Point) :=
  (V x - V (x.1,x.2-d)) / d

theorem translated_strip (f : Point → ℝ) (t s d : ℝ) :
    (∫ x in strip t s, f (x.1,x.2+d)) = ∫ x in strip t s, f x := by
  have hm : MeasurableSet (strip t s) := measurableSet_Ioc.prod MeasurableSet.univ
  rw [← integral_indicator hm, ← integral_indicator hm,
    ← integral_add_right_eq_self ((strip t s).indicator f) ((0,d) : Point)]
  apply integral_congr_ae
  exact Eventually.of_forall fun ⟨x,y⟩ => by simp [indicator,strip,Prod.mk_add_mk]

theorem shift_int (hv : Integrable V) (d : ℝ) :
    Integrable (fun x : Point => V (x.1,x.2-d)) := by
  have he : (fun x : Point => V (x.1,x.2-d)) = fun x => V (x+((0,-d):Point)) := by
    funext x
    exact congrArg V (Prod.ext (by simp) (by simp [sub_eq_add_neg]))
  rw [he]
  exact hv.comp_add_right _

theorem backDiff_int (d : ℝ) (hv : Integrable V) : Integrable (backDiff d V) := by
  have h := shift_int hv d
  exact (hv.sub h).div_const _

theorem stripTest_int (q : Probe u a k j) (hv : Integrable V) :
    IntegrableOn (fun x => k x.2 * V x) (strip t s) := by
  obtain ⟨L,_,hL⟩ := (supported_bound q.continuous fun _ h => (q.support _ h).1).2
  exact (hv.bdd_mul (q.continuous.measurable.comp measurable_snd).aestronglyMeasurable
    (Eventually.of_forall fun x => hL x.2)).integrableOn

theorem stripTest_add (q : Probe u a k j) (hv : Integrable V) (hr : Integrable R) :
    stripTest t s (fun x => V x + R x) k = stripTest t s V k + stripTest t s R k := by
  simp only [stripTest,mul_add]
  exact integral_add (stripTest_int q hv) (stripTest_int q hr)

theorem stripTest_sub (q : Probe u a k j) (hv : Integrable V) (hr : Integrable R) :
    stripTest t s (fun x => V x - R x) k = stripTest t s V k - stripTest t s R k := by
  simp only [stripTest,mul_sub]
  exact integral_sub (stripTest_int q hv) (stripTest_int q hr)

theorem stripTest_pair (t s : ℝ) (F p G : Point → ℝ) (k : ℝ → ℝ) :
    stripTest t s (fun x => G x * (F x * p x)) k = gridPair t s F p G k := by
  rw [gridPair_strip]
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

theorem stripTest_ibp (q : Probe u a k j) (hv : Integrable V) (d : ℝ) :
    stripTest t s (backDiff d V) k = -stripTest t s V (dProbe k d) := by
  have h := shift_int hv d
  obtain ⟨L,_,hL⟩ := (supported_bound q.continuous fun _ h => (q.support _ h).1).2
  have hi : IntegrableOn (fun x : Point => k (x.2+d) * V x) (strip t s) :=
    (hv.bdd_mul (q.continuous.measurable.comp
      (measurable_snd.add_const d)).aestronglyMeasurable
      (Eventually.of_forall fun x => hL (x.2+d))).integrableOn
  have he : (∫ x in strip t s, k x.2 * V (x.1,x.2-d)) =
      ∫ x in strip t s, k (x.2+d) * V x := by
    rw [← translated_strip (fun x : Point => k x.2 * V (x.1,x.2-d)) t s d]
    simp
  simp only [stripTest,backDiff,dProbe,← mul_div_assoc,div_mul_eq_mul_div,
    mul_sub,sub_mul]
  rw [integral_div,integral_div,integral_sub (stripTest_int q hv) (stripTest_int q h),
    integral_sub hi (stripTest_int q hv),he]
  ring

theorem stripTest_time (q : Probe u a k j) (ht : t ≤ s) (hS : UnitRow S)
    (hv : Integrable V)
    (ha : ∀ y, AbsolutelyContinuousOnInterval (fun r => S (r,y)) t s)
    (hd : ∀ᵐ r ∂volume.restrict (Ioc t s),
      ∀ y, HasDerivAt (fun time => S (time,y)) (V (r,y)) r) :
    stripTest t s V k = mass S k s - mass S k t := by
  have hi : Integrable (fun x => k x.2 * V x)
      ((volume.restrict (Ioc t s)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact stripTest_int q hv
  have him (r : ℝ) : Integrable (fun y => k y * S (r,y)) :=
    (probe_integrable q).mul_bdd
      (hS.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun y => hS.norm_le (r,y))
  unfold stripTest mass
  change (∫ x, k x.2 * V x ∂((volume : Measure ℝ).prod volume).restrict (Ioc t s ×ˢ univ)) = _
  rw [← Measure.restrict_prod_eq_prod_univ,integral_prod_symm _ hi,← integral_sub (him s) (him t)]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [integral_const_mul,← mul_sub,← (ha y).integral_deriv_eq_sub,intervalIntegral.integral_of_le ht]
  congr 1
  exact integral_congr_ae (hd.mono fun _ hx => (hx y).deriv.symm)

end LSV.ProductMeasure
