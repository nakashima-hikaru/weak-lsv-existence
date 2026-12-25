module

public import LSV.NormalApproximation

@[expose] public section

/-!
# §6. Uniform single-row consequence for the conditional construction
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

universe u v
namespace LSV.NormalStep
open TerminalLaw

/-- Combining Lemma 6.1 with the quantile transform. Ω carries a
standardized martingale under a conditional segment law. Ω' carries
a base increment D whose standardized law is normal. The laws and the
two spaces can depend on the row. The same delta works for all rows. -/
theorem single_row {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ e : ℝ, 0 < e → e < δ →
      ∀ {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {K : I → Ω → ℝ} {ℱ : Filtration I m} (J : SmallJumps K ℱ P e)
        {Ω' : Type v} [MeasurableSpace Ω'] {Q : Measure Ω'} {D : Ω' → ℝ}
        {ν : ProbabilityMeasure ℝ} {Δ : ℝ}, 0 < Δ →
      MeasurePreserving (fun ω ↦ D ω / √Δ) Q (normal : Measure ℝ) →
      MeasurePreserving (fun x ↦ x / √Δ) (ν : Measure ℝ) (J.law : Measure ℝ) →
      MeasurePreserving (fun ω ↦ xi ν (√Δ) (D ω)) Q (ν : Measure ℝ) ∧
      Integrable (fun ω ↦ (D ω - xi ν (√Δ) (D ω))^2) Q ∧
      (∫ ω, (D ω - xi ν (√Δ) (D ω))^2 ∂Q) ≤ Δ * ε := by
  obtain ⟨δ,hδ,hδ'⟩ := uniform_normal.{u} hε
  refine ⟨δ,hδ,?_⟩
  intro e he he' Ω m P hP K ℱ J Ω' m' Q D ν Δ hΔ hD hm
  exact ⟨xi_law ν hD,
    coupling_integrable (Real.sqrt_pos.2 hΔ) hD hm J.second,
    coupling_bound hΔ hD hm (hδ' e he he' J).le⟩

end LSV.NormalStep
