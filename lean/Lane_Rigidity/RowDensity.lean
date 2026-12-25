/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
The auxiliary rigidity argument: recover both densities with respect to τ = vR+PiLaw.
The level function is positive and finite, but need not be bounded or
R-integrable. The final statement uses only an inequality for the selected
test, not a comparison for every bounded Borel function.
-/
module

public import Lane_Rigidity.Rows
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace LSV.Rigidity

variable {α : Type*} [MeasurableSpace α]

/-- For two σ-finite measures pick a Borel version of their mixing
fraction defined and in [0,1] everywhere. -/
theorem mixing_fraction (V PiLaw : Measure α) [SigmaFinite V] [SigmaFinite PiLaw] :
    ∃ a : α → ℝ, Measurable a ∧ (∀ y, 0 ≤ a y ∧ a y ≤ 1) ∧
      PiLaw = (V+PiLaw).withDensity (density a) ∧
      V = (V+PiLaw).withDensity (density (fun y => 1-a y)) := by
  let τ := V + PiLaw
  have hV : V ≪ τ := (Measure.AbsolutelyContinuous.refl V).add_right PiLaw
  have hPiLaw : PiLaw ≪ τ := (Measure.AbsolutelyContinuous.refl PiLaw).add_right' V
  have hsum : ∀ᵐ y ∂τ, (V.rnDeriv τ y).toReal + (PiLaw.rnDeriv τ y).toReal = 1 := by
    filter_upwards [V.rnDeriv_add' PiLaw τ, τ.rnDeriv_self, V.rnDeriv_lt_top τ,
      PiLaw.rnDeriv_lt_top τ] with y ha hb hc hd
    change τ.rnDeriv τ y = V.rnDeriv τ y + PiLaw.rnDeriv τ y at ha
    rw [← ENNReal.toReal_add hc.ne hd.ne, ← ha, hb, ENNReal.toReal_one]
  let a := fun y => min 1 (PiLaw.rnDeriv τ y).toReal
  have ha : Measurable a :=
    measurable_const.min (PiLaw.measurable_rnDeriv τ).ennreal_toReal
  have hbound (y : α) : 0 ≤ a y ∧ a y ≤ 1 :=
    ⟨le_min zero_le_one ENNReal.toReal_nonneg, min_le_left _ _⟩
  have he : ∀ᵐ y ∂τ, a y = (PiLaw.rnDeriv τ y).toReal := by
    filter_upwards [hsum] with y hy
    exact min_eq_right (by linarith [ENNReal.toReal_nonneg (a := V.rnDeriv τ y)])
  refine ⟨a,ha,hbound,?_,?_⟩
  · apply (PiLaw.withDensity_rnDeriv_eq τ hPiLaw).symm.trans
    apply withDensity_congr_ae
    filter_upwards [he, PiLaw.rnDeriv_lt_top τ] with y hy ht
    rw [density, hy, ENNReal.ofReal_toReal ht.ne]
  · apply (V.withDensity_rnDeriv_eq τ hV).symm.trans
    apply withDensity_congr_ae
    filter_upwards [he, hsum, V.rnDeriv_lt_top τ] with y hy hz ht
    have hx : 1 - a y = (V.rnDeriv τ y).toReal := by linarith
    rw [density, hx, ENNReal.ofReal_toReal ht.ne]

/-- The canonical version of the two density formulas used in (4.2). -/
theorem level_densities (R PiLaw : Measure α) [IsProbabilityMeasure R]
    [IsProbabilityMeasure PiLaw] {v : α → ℝ} (hv : ∀ y, 0 < v y) (hm : Measurable v) :
    ∃ a : α → ℝ, Measurable a ∧ (∀ y, 0 ≤ a y ∧ a y ≤ 1) ∧
      R = (R.withDensity (density v)+PiLaw).withDensity (density (reciprocalPart v a)) ∧
      PiLaw = (R.withDensity (density v)+PiLaw).withDensity (density a) := by
  have : SigmaFinite (R.withDensity (density v)) := SigmaFinite.withDensity_ofReal v
  obtain ⟨a, ha, hb, hPiLaw, hV⟩ := mixing_fraction (R.withDensity (density v)) PiLaw
  refine ⟨a,ha,hb,?_,hPiLaw⟩
  have hD : Measurable (density v) := hm.ennreal_ofReal
  have hE : Measurable (density (fun y => 1 - a y)) :=
    (measurable_const.sub ha).ennreal_ofReal
  have hzero : ∀ᵐ y ∂R, density v y ≠ 0 :=
    Eventually.of_forall fun y => (ENNReal.ofReal_pos.mpr (hv y)).ne'
  have htop : ∀ᵐ y ∂R, density v y ≠ ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_ne_top
  have hback := withDensity_inv_same hD hzero htop
  erw [hV, ← withDensity_mul _ hE hD.inv] at hback
  apply hback.symm.trans
  apply withDensity_congr_ae
  exact Eventually.of_forall fun y => by
    change ENNReal.ofReal (1-a y) * (ENNReal.ofReal (v y))⁻¹ =
      ENNReal.ofReal ((1-a y) / v y)
    rw [ENNReal.ofReal_div_of_pos (hv y), div_eq_mul_inv]

/-- Sufficient one-row test for size bias. Its inequality is the remaining
input at this step; below we extract only the actual RN test. -/
theorem size_bias_of_rn_test (R PiLaw : Measure α) [IsProbabilityMeasure R]
    [IsProbabilityMeasure PiLaw] {v : α → ℝ} (hv : ∀ y, 0 < v y) (hm : Measurable v)
    (hpair : ∀ a : α → ℝ, Measurable a → (∀ y, 0 ≤ a y ∧ a y ≤ 1) →
      R = (R.withDensity (density v)+PiLaw).withDensity (density (reciprocalPart v a)) →
      PiLaw = (R.withDensity (density v)+PiLaw).withDensity (density a) →
      (∫ p, pairTest v a p ∂R.prod PiLaw) ≤ ∫ y, a y ∂R) :
    ∃ m : ℝ, 0 < m ∧ (∫⁻ y, density v y ∂R) = ENNReal.ofReal m ∧
      R.withDensity (density v) = ENNReal.ofReal m • PiLaw := by
  have : SigmaFinite (R.withDensity (density v)) := SigmaFinite.withDensity_ofReal v
  obtain ⟨a,ha,hb,hR,hPiLaw⟩ := level_densities R PiLaw hv hm
  exact size_bias_of_pair_test _ R PiLaw hv hm ha hb hR hPiLaw (hpair a ha hb hR hPiLaw)

end LSV.Rigidity
