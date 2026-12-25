module

public import Lane_Flux.FluxRoot

@[expose] public section

/-!
# §5. Positive sets, singular parts and finite Borel density versions

All density statements are relative to the declared measure. No atomless
or a priori absolutely continuous reference occupation is required.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace LSV.BernsteinGrid

variable {X : Type*} [MeasurableSpace X] {μ π : Measure X} {v w : X → ℝ}

lemma weighted_ac (π : Measure X) (v : X → ℝ) : weighted π v ≪ π :=
  withDensity_absolutelyContinuous _ _

lemma weighted_ac_of_pos (hv : Measurable v) (hw : Measurable w)
    (hp : ∀ᵐ x ∂π, 0 < v x → 0 < w x) : weighted π v ≪ weighted π w := by
  apply Measure.ae_le_iff_absolutelyContinuous.mp
  intro s hs
  change ∀ᵐ x ∂weighted π v, x ∈ s
  change ∀ᵐ x ∂weighted π w, x ∈ s at hs
  rw [weighted,ae_withDensity_iff hw.ennreal_ofReal] at hs
  rw [weighted,ae_withDensity_iff hv.ennreal_ofReal]
  filter_upwards [hp,hs] with x hx hy
  intro h
  exact hy (ENNReal.ofReal_ne_zero_iff.mpr (hx (ENNReal.ofReal_ne_zero_iff.mp h)))

lemma weighted_singular_zero [IsFiniteMeasure μ] [IsFiniteMeasure π]
    (hac : weighted π w ≪ μ) : weighted (π.singularPart μ) w = 0 := by
  have hle : weighted (π.singularPart μ) w ≤ weighted π w := by
    conv_rhs => rw [← π.rnDeriv_add_singularPart μ]
    rw [weighted,weighted,withDensity_add_measure]
    intro s
    rw [add_apply]
    exact le_add_self
  exact Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular
    ((Measure.absolutelyContinuous_of_le hle).trans hac)
    (Measure.mutuallySingular_singularPart π μ).withDensity

lemma density_nonneg (π μ : Measure X) (x : X) : 0 ≤ rootDensity π μ x :=
  ENNReal.toReal_nonneg

lemma density_integrable (π μ : Measure X) [IsFiniteMeasure π] :
    Integrable (rootDensity π μ) μ := Measure.integrable_toReal_rnDeriv

lemma densityPart (π μ : Measure X) [IsFiniteMeasure π] :
    weighted μ (rootDensity π μ) = μ.withDensity (π.rnDeriv μ) := by
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top π μ] with x hx
  exact ENNReal.ofReal_toReal hx.ne

lemma density_le (π μ : Measure X) [IsFiniteMeasure π] :
    weighted μ (rootDensity π μ) ≤ π := by
  rw [densityPart]
  exact Measure.withDensity_rnDeriv_le _ _

lemma density_decomposition (π μ : Measure X) [IsFiniteMeasure π] [IsFiniteMeasure μ] :
    weighted μ (rootDensity π μ) + π.singularPart μ = π := by
  rw [densityPart]
  exact π.rnDeriv_add_singularPart μ

lemma density_support [IsFiniteMeasure π] (μ : Measure X) {p : X → Prop}
    (hs : ∀ᵐ x ∂π, p x) : ∀ᵐ x ∂μ, 0 < rootDensity π μ x → p x := by
  have h : ∀ᵐ x ∂weighted μ (rootDensity π μ), p x := ae_mono (density_le π μ) hs
  rw [weighted,ae_withDensity_iff (rootDensity_meas _ _).ennreal_ofReal] at h
  exact h.mono fun _ hx hpos ↦ hx (ENNReal.ofReal_ne_zero_iff.mpr hpos)

lemma density_weighted [IsFiniteMeasure π] [IsFiniteMeasure μ]
    (hm : Measurable w) (hw : ∀ᵐ x ∂μ, 0 ≤ w x) :
    rootDensity (weighted π w) μ =ᵐ[μ] (fun x ↦ w x * rootDensity π μ x) := by
  have h := Measure.rnDeriv_withDensity_left (ν := μ) (μ := π) hm.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  filter_upwards [h,hw] with x hx hx'
  rw [rootDensity,weighted,hx,ENNReal.toReal_mul,ENNReal.toReal_ofReal hx']
  rfl

lemma density_weighted_eq [IsFiniteMeasure π] [IsFiniteMeasure μ]
    (hm : Measurable w) (hw : ∀ᵐ x ∂μ, 0 ≤ w x) (hi : IsFiniteMeasure (weighted π w))
    (hac : weighted π w ≪ μ) :
    weighted μ (fun x ↦ w x * rootDensity π μ x) = weighted π w := by
  apply Eq.trans _ (rootDensity_eq hac)
  exact withDensity_congr_ae ((density_weighted hm hw (π := π)).symm.mono
    fun _ h ↦ congrArg ENNReal.ofReal h)

lemma density_weighted_int [IsFiniteMeasure π] [IsFiniteMeasure μ]
    (hm : Measurable w) (hw : ∀ᵐ x ∂μ, 0 ≤ w x) (hi : IsFiniteMeasure (weighted π w)) :
    Integrable (fun x ↦ w x * rootDensity π μ x) μ :=
  (density_integrable (weighted π w) μ).congr (density_weighted hm hw)

end LSV.BernsteinGrid
