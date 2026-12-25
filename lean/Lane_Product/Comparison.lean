module

public import Lane_Product.Legacy.LocalProduct
public import Lane_Product.DensityTransfer

@[expose] public section

/-!
# From the two interval tests to the §8 flux-a.e. product bound.

This is the direction of Theorem 3.1 needed by Section 8.  For the
application we work directly with CDFs and tests integrated on time
intervals.  In particular no Radon representation, and no opposite
inequality for the density of the product measure, is used here.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace LSV.ProductMeasure
open Forward

/-- A measurable [0,1]-valued representative. -/
structure UnitRow {α : Type*} [MeasurableSpace α] (f : α → ℝ) : Prop where
  measurable : Measurable f
  bound : ∀ x, f x ∈ Icc (0 : ℝ) 1

namespace UnitRow
variable {α : Type*} [MeasurableSpace α] {f g : α → ℝ} {μ : Measure α}

theorem norm_le (hf : UnitRow f) (x : α) : ‖f x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (hf.bound x).1]
  exact (hf.bound x).2

theorem mul_left (hf : UnitRow f) (hg : Integrable g μ) :
    Integrable (fun x => f x * g x) μ :=
  hg.bdd_mul hf.measurable.aestronglyMeasurable (Eventually.of_forall hf.norm_le)

theorem mul_right (hf : UnitRow f) (hg : Integrable g μ) :
    Integrable (fun x => g x * f x) μ :=
  (hf.mul_left hg).congr (Eventually.of_forall fun _ => mul_comm _ _)

end UnitRow

variable {S Q F H r p χ : Point → ℝ} {q ξ Λ : Measure Point}

/-- This records the *inputs*, not the desired inequality:
on every interior time interval, the primitive evolution,
a one-sided product test and the spatial CDF derivative identity.
The weighting is performed on q, including its singular part. -/
def CoarseTests (S Q F H r p χ : Point → ℝ) (q : Measure Point)
    (I J : Set ℝ) : Prop :=
  Tested S (fun x => χ x * (Q x * F x)) (fun x => F x * p x)
    (fun x => H x * p x) (q.withDensity (fun x => ENNReal.ofReal (r x))) I J

/-- The forward-window proof works on every open slab with a single
fixed coarse weight.  It retains singular mass right up to the
Lebesgue differentiation step in the forward parabolic windows. -/
theorem product_slab [IsFiniteMeasure ξ] {I J : Set ℝ}
    (hI : IsOpen I) (hJ : IsOpen J)
    (hq : q = volume.withDensity (fun x => ENNReal.ofReal (Q x)) + ξ)
    (hx : (volume : Measure Point) ⟂ₘ ξ)
    (hQ : Measurable Q) (hQ₀ : ∀ x, 0 ≤ Q x) (iQ : Integrable Q)
    (hF : Measurable F) (iF : Integrable F)
    (hH : Measurable H) (iH : Integrable H)
    (iQF : Integrable (fun x => Q x * F x))
    (hr : UnitRow r) (hp : UnitRow p) (hc : UnitRow χ)
    (hs : Cumulative S) (he : CoarseTests S Q F H r p χ q I J) :
    ∀ᵐ x ∂(volume : Measure Point).restrict (I ×ˢ J),
      χ x * (Q x * F x) ≤ (Q x * r x) * (F x * p x) := by
  obtain ⟨hd, hx'⟩ := weighted_decomposition hq hx hQ hQ₀ hr.measurable
  let : IsFiniteMeasure (ξ.withDensity (fun x => ENNReal.ofReal (r x))) :=
    subdensity_finite fun x => (hr.bound x).2
  unfold CoarseTests at he
  rw [hd] at he
  exact one_sided_3_1 hI hJ hs
    (hc.measurable.mul (hQ.mul hF)) (hc.mul_left iQF)
    (hF.mul hp.measurable) (hp.mul_right iF)
    (hH.mul hp.measurable) (hp.mul_right iH)
    (hQ.mul hr.measurable) (hr.mul_right iQ)
    (fun x => mul_nonneg (hQ₀ x) (hr.bound x).1) hx' he

/-- The §8 conclusion on the reference flux measure. The CDF may be
different on each slab; neither λ≪q in the reverse direction, nor a
joint density of the occupation law, is an assumption. -/
theorem product_comparison [IsFiniteMeasure ξ] {ι : Type*} [Countable ι]
    {I J : ι → Set ℝ} {C : ι → Point → ℝ}
    (hI : ∀ i, IsOpen (I i)) (hJ : ∀ i, IsOpen (J i))
    (hcov : ∀ᵐ x ∂Λ, ∃ i, x ∈ I i ×ˢ J i)
    (hdom : Λ ≪ volume.withDensity (fun x => ENNReal.ofReal (Q x * F x)))
    (hq : q = volume.withDensity (fun x => ENNReal.ofReal (Q x)) + ξ)
    (hx : (volume : Measure Point) ⟂ₘ ξ)
    (hQ : Measurable Q) (hQ₀ : ∀ x, 0 ≤ Q x) (iQ : Integrable Q)
    (hF : Measurable F) (iF : Integrable F)
    (hH : Measurable H) (iH : Integrable H)
    (iQF : Integrable (fun x => Q x * F x))
    (hr : UnitRow r) (hp : UnitRow p) (hc : UnitRow χ)
    (hs : ∀ i, Cumulative (C i))
    (he : ∀ i, CoarseTests (C i) Q F H r p χ q (I i) (J i)) :
    ∀ᵐ x ∂Λ, χ x ≤ r x * p x :=
  cancel_flux_cover (fun i => (hI i).measurableSet.prod (hJ i).measurableSet)
    hcov hdom (hQ.mul hF) fun i =>
      product_slab (hI i) (hJ i) hq hx hQ hQ₀ iQ hF iF hH iH iQF
        hr hp hc (hs i) (he i)

end LSV.ProductMeasure
