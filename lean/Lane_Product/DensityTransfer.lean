module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Section 8. Changing the reference measure in the product bound.

The singular part of q is *not* assumed to vanish. Multiplication by
an occupation weight r preserves singularity, whereas the inequality
for the density is transferred to the flux measure λ using λ ≪ QF dx.
No cancellation at points at which QF vanishes is needed.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace LSV.ProductMeasure

variable {α : Type*} [MeasurableSpace α]
  {μ ξ q Λ : Measure α} {Q F r p χ : α → ℝ}

/-- Lebesgue decomposition of the occupation measure after weighting. -/
theorem weighted_decomposition
    (hq : q = μ.withDensity (fun x => ENNReal.ofReal (Q x)) + ξ)
    (hx : μ ⟂ₘ ξ) (hQ : Measurable Q) (hQ₀ : ∀ x, 0 ≤ Q x)
    (hr : Measurable r) :
    q.withDensity (fun x => ENNReal.ofReal (r x)) =
      μ.withDensity (fun x => ENNReal.ofReal (Q x * r x)) +
        ξ.withDensity (fun x => ENNReal.ofReal (r x)) ∧
    μ ⟂ₘ ξ.withDensity (fun x => ENNReal.ofReal (r x)) := by
  refine ⟨?_, (hx.symm.withDensity).symm⟩
  rw [hq, withDensity_add_measure,
    ← withDensity_mul μ hQ.ennreal_ofReal hr.ennreal_ofReal]
  congr 2
  funext x
  exact (ENNReal.ofReal_mul (hQ₀ x)).symm

theorem subdensity_finite [IsFiniteMeasure ξ] (hr : ∀ x, r x ≤ 1) :
    IsFiniteMeasure (ξ.withDensity (fun x => ENNReal.ofReal (r x))) := by
  have h : ξ.withDensity (fun x => ENNReal.ofReal (r x)) ≤ ξ := by
    refine (withDensity_mono (g := 1) ?_).trans_eq withDensity_one
    exact Eventually.of_forall fun x => ENNReal.ofReal_le_one.mpr (hr x)
  exact ⟨(h _).trans_lt (measure_lt_top ξ _)⟩

/-- Local form, valid even if the set is not a rectangle. -/
theorem cancel_flux_on {A : Set α} (hA : MeasurableSet A)
    (hdom : Λ ≪ μ.withDensity (fun x => ENNReal.ofReal (Q x * F x)))
    (hf : Measurable (fun x => Q x * F x))
    (h : ∀ᵐ x ∂μ.restrict A, χ x * (Q x * F x) ≤ (Q x * r x) * (F x * p x)) :
    ∀ᵐ x ∂Λ, x ∈ A → χ x ≤ r x * p x := by
  refine hdom.ae_le ((ae_withDensity_iff hf.ennreal_ofReal).mpr ?_)
  filter_upwards [(ae_restrict_iff' hA).mp h] with x hx hpos ha
  have h₀ : 0 < Q x * F x := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hpos)
  apply le_of_mul_le_mul_right _ h₀
  exact (hx ha).trans_eq (by ring)

/-- Passing from each coarse slab to the entire domain requires
only a countable cover modulo a λ-null set. -/
theorem cancel_flux_cover {ι : Type*} [Countable ι] {A : ι → Set α}
    (hA : ∀ i, MeasurableSet (A i)) (hcov : ∀ᵐ x ∂Λ, ∃ i, x ∈ A i)
    (hdom : Λ ≪ μ.withDensity (fun x => ENNReal.ofReal (Q x * F x)))
    (hf : Measurable (fun x => Q x * F x))
    (h : ∀ i, ∀ᵐ x ∂μ.restrict (A i),
      χ x * (Q x * F x) ≤ (Q x * r x) * (F x * p x)) :
    ∀ᵐ x ∂Λ, χ x ≤ r x * p x := by
  have hc : ∀ᵐ x ∂Λ, ∀ i, x ∈ A i → χ x ≤ r x * p x :=
    ae_all_iff.mpr fun i => cancel_flux_on (hA i) hdom hf (h i)
  filter_upwards [hc, hcov] with x hx hi
  obtain ⟨i, hi⟩ := hi
  exact hx i hi

end LSV.ProductMeasure
