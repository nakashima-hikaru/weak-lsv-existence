/- Forward-window auxiliary proof.
   Its use in the main proof is restricted to the upper bound for the narrowly continuous
   cumulative functions in §8, not to the full Radon assertion in §3. -/
/-
Interval testing for the one-sided product argument. Only spatial C¹
tests are used. The application takes all initial and terminal times
because the limiting measures are narrowly continuous.
-/
module

public import Lane_Product.Legacy.StripEstimate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
namespace LSV.ProductMeasure.Forward

structure Probe (u h : ℝ) (k j : ℝ → ℝ) : Prop where
  derivative : ∀ x, HasDerivAt k (j x) x
  cont : Continuous j
  support : ∀ x, h ≤ |x-u| → k x = 0 ∧ j x = 0

variable {u h t s : ℝ} {k j : ℝ → ℝ} {S V b : Point → ℝ} {p : Point}

theorem bump_probe (hh : 0 < h) (u : ℝ) : Probe u h (spatial h u) (slope h u) :=
  ⟨spatial_deriv _ _,slope_cont _ _,fun _ hy => spatial_small hh hy⟩

theorem line_cont (S : Point → ℝ) (p : Point) (d : ℝ) :
    Continuous (tangentLine S p d) :=
  continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))

theorem Probe.continuous (q : Probe u h k j) : Continuous k :=
  continuous_iff_continuousAt.mpr fun x => (q.derivative x).continuousAt

theorem Probe.line (q : Probe u h k j) (S : Point → ℝ) (p : Point) (d : ℝ) :
    Probe u h (fun y => tangentLine S p d y * k y)
      (fun y => d*k y + tangentLine S p d y*j y) := by
  refine ⟨?_,(continuous_const.mul q.continuous).add ((line_cont S p d).mul q.cont),?_⟩
  · intro y
    have ht : HasDerivAt (tangentLine S p d) d y := by
      simpa only [mul_one] using!
        ((((hasDerivAt_id' y).sub_const p.2).const_mul d).const_add (S p))
    exact ht.mul (q.derivative y)
  · intro y hy
    simp [(q.support y hy).1,(q.support y hy).2]

theorem Probe.vanish (q : Probe u h k j) (hh : 0 < h) (t s : ℝ) :
    (∫ z in rect (t,u) s h, j z.2) = 0 := by
  have he : (∫ y in Icc (u-h) (u+h), j y) = 0 := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : u-h ≤ u+h),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := k) (fun y _ => q.derivative y) (q.cont.intervalIntegrable _ _),
      (q.support (u+h) (by rw [add_sub_cancel_left]; exact le_abs_self _)).1,
      (q.support (u-h) (by rw [sub_right_comm,sub_self,zero_sub,abs_neg]; exact le_abs_self _)).1,
      sub_self]
  have H := setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun _ : ℝ => (1 : ℝ)) j (Ioc t s) (Icc (u-h) (u+h))
  rw [he,mul_zero] at H
  simpa only [one_mul] using! H

/-- Boundedness is needed only on the rectangle. -/
theorem slice_mul {f : Point → ℝ} {k : ℝ → ℝ}
    (hc : Continuous k) (hi : IntegrableOn f (rect p s h)) :
    IntegrableOn (fun q => k q.2 * f q) (rect p s h) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := p.2-h) (b := p.2+h)).exists_bound_of_continuousOn
    hc.continuousOn
  exact hi.bdd_mul ((hc.measurable.comp measurable_snd).aestronglyMeasurable)
    ((ae_restrict_mem (rect_measurable p s h)).mono fun q hq => hC q.2 hq.2)

theorem slice_int {k : ℝ → ℝ} (hc : Continuous k) :
    IntegrableOn (fun q => k q.2) (rect p s h) := by
  have hi := slice_mul hc
    (show IntegrableOn (fun _ : Point => (1 : ℝ)) (rect p s h) from
      integrable_const _)
  exact Integrable.congr hi (Eventually.of_forall fun y => mul_one _)

theorem Cumulative.mul {f : Point → ℝ} {μ : Measure Point} (hs : Cumulative S)
    (hi : Integrable f μ) : Integrable (fun q => S q * f q) μ := by
  obtain ⟨B,hB⟩ := hs.bounded
  exact hi.bdd_mul hs.measurable.aestronglyMeasurable
    (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hB q)

def rate (V b : Point → ℝ) (k j : ℝ → ℝ) (q : Point) :=
  -V q * j q.2 + b q * k q.2

theorem Probe.rate_int (q : Probe p.2 h k j)
    (iv : Integrable V) (ib : Integrable b) :
    IntegrableOn (rate V b k j) (rect p s h) := by
  have h₁ : IntegrableOn (fun z => j z.2 * -V z) (rect p s h) := slice_mul q.cont iv.neg.integrableOn
  have h₂ : IntegrableOn (fun z => k z.2 * b z) (rect p s h) := slice_mul q.continuous ib.integrableOn
  exact (h₁.add h₂).congr (Eventually.of_forall fun z => by dsimp [rate]; ring)

def mass (S : Point → ℝ) (k : ℝ → ℝ) (s : ℝ) := ∫ y, k y * S (s,y)

def PrimitiveTest (S V b : Point → ℝ) (p : Point) (s h : ℝ) : Prop :=
  ∀ k j : ℝ → ℝ, Probe p.2 h k j →
    mass S k s - mass S k p.1 = ∫ z in rect p s h, rate V b k j z

def ProductTest (S g V b : Point → ℝ) (p : Point) (s h : ℝ) : Prop :=
  ∀ k j : ℝ → ℝ, Probe p.2 h k j → (∀ y, 0 ≤ k y) →
    (∫ z in rect p s h, k z.2 * g z) ≤
      (mass (fun q => S q^2) k p.1 - mass (fun q => S q^2) k s)/2 +
      ∫ z in rect p s h, S z * rate V b k j z

def DerivativeTest (S : Point → ℝ) (ν : Measure Point) (p : Point) (s h : ℝ) : Prop :=
  ∀ k j : ℝ → ℝ, Probe p.2 h k j →
    (∫ z in rect p s h, k z.2 ∂ν) = -(∫ z in rect p s h, S z * j z.2)

theorem PrimitiveTest.subtract (e : PrimitiveTest S V b p s h) (hh : 0 < h)
    (iv : Integrable V) (ib : Integrable b) (q : Probe p.2 h k j) (z : ℝ) :
    mass S k s - mass S k p.1 =
    ∫ w in rect p s h, (-(V w-z) * j w.2 + b w * k w.2) := by
  have he : (fun w : Point => -(V w-z) * j w.2 + b w * k w.2) =
      fun w => rate V b k j w + z*j w.2 := by
    funext w
    unfold rate
    ring
  rw [he,e _ _ q,integral_add (q.rate_int iv ib) ((slice_int q.cont).const_mul z),
    integral_const_mul,q.vanish hh,mul_zero,add_zero]

theorem shifted_of_primitive (hh : 0 < h) (iv : Integrable V) (ib : Integrable b)
    (e : ∀ u, |u-p.2| ≤ 2*h → ∀ s ∈ Ioc p.1 (finish p h), PrimitiveTest S V b (p.1,u) s h) :
    Shifted S V b p h :=
  (ae_restrict_mem (show MeasurableSet (region p h) from rect_measurable _ _ _)).mono
    fun _w hw u hu => (e u hu _ hw.1).subtract hh iv ib (bump_probe hh u) (V p)

end LSV.ProductMeasure.Forward
