module

public import LSV.CampbellNN

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace LSV.Arrows
variable {E : Type} [MeasurableSpace E] [Nonempty E]

/-! # Real integrable strict-past rewards. -/
variable {τ : E → ℝ} {G : E → Sample E → ℝ}
variable (Λ : Measure E) [IsFiniteMeasure Λ]

theorem campbell_nonneg
    (hG : Measurable (Function.uncurry G)) (hc : Causal τ G)
    (hI : Integrable (fun p : Sample E × E ↦ G p.2 p.1) ((sample Λ).prod Λ))
    (hpos : ∀ e ω, 0 ≤ G e ω) :
    Integrable (fun ω ↦ total ω (fun e ↦ G e ω)) (sample Λ) ∧
    ∫ ω, total ω (fun e ↦ G e ω) ∂sample Λ =
      ∫ p, G p.2 p.1 ∂(sample Λ).prod Λ := by
  let f : Sample E → ℝ := fun ω ↦ total ω (fun e ↦ G e ω)
  have hf : Measurable f :=
    measurable_total measurable_id (hG.comp measurable_swap)
  have hp : 0 ≤ᵐ[sample Λ] f :=
    ae_of_all _ fun ω ↦ Finset.sum_nonneg (fun _ _ ↦ hpos _ ω)
  have hprod : 0 ≤ᵐ[(sample Λ).prod Λ] (fun p ↦ G p.2 p.1) :=
    ae_of_all _ fun _ ↦ hpos _ _
  have he : ∫⁻ ω, ENNReal.ofReal (f ω) ∂sample Λ =
      ∫⁻ p, ENNReal.ofReal (G p.2 p.1) ∂(sample Λ).prod Λ := by
    rw [lintegral_prod (fun p : Sample E × E ↦ ENNReal.ofReal (G p.2 p.1)) (hG.comp measurable_swap).ennreal_ofReal.aemeasurable]
    refine (lintegral_congr ?_).trans (campbell_nn (G := fun e ω ↦ ENNReal.ofReal (G e ω))
      Λ hG.ennreal_ofReal (τ := τ) (fun e ω η h ↦ congrArg ENNReal.ofReal (hc e ω η h)))
    intro ω
    exact ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hpos _ _)
  have hi : Integrable f (sample Λ) :=
    ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).mpr
      (he.trans_lt ((hasFiniteIntegral_iff_ofReal hprod).mp hI.2))⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp,
    ← ofReal_integral_eq_lintegral_ofReal hI hprod] at he
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hp),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hprod)] using congrArg ENNReal.toReal he

/-- Exact conditional compensation, once a past event is included in the reward. -/
theorem campbell
    (hG : Measurable (Function.uncurry G)) (hc : Causal τ G)
    (hI : Integrable (fun p : Sample E × E ↦ G p.2 p.1) ((sample Λ).prod Λ)) :
    Integrable (fun ω ↦ total ω (fun e ↦ G e ω)) (sample Λ) ∧
    ∫ ω, total ω (fun e ↦ G e ω) ∂sample Λ =
      ∫ ω, ∫ e, G e ω ∂Λ ∂sample Λ := by
  let a (e : E) (ω : Sample E) := |G e ω| + G e ω
  let b (e : E) (ω : Sample E) := |G e ω|
  have hbm : Measurable (Function.uncurry b) := by
    change Measurable (fun p : E × Sample E ↦ |G p.1 p.2|)
    simp_rw [← Real.norm_eq_abs]
    exact hG.norm
  obtain ⟨ha, ea⟩ := campbell_nonneg Λ (G := a) (hbm.add hG)
    (τ := τ) (by intro e ω η h; simp [a,hc e ω η h])
    (hI.abs.add hI) (by intro e ω; unfold a; linarith [neg_le_abs (G e ω)])
  obtain ⟨hb, eb⟩ := campbell_nonneg Λ (G := b) hbm
    (τ := τ) (by intro e ω η h; simp [b,hc e ω η h])
    hI.abs (fun _ _ ↦ abs_nonneg _)
  have h : (fun ω ↦ total ω (fun e ↦ G e ω)) =
      (fun ω ↦ total ω (fun e ↦ a e ω) - total ω (fun e ↦ b e ω)) := by
    funext ω
    simp [total, a, b, Finset.sum_add_distrib]
  rw [h]
  refine ⟨ha.sub hb, ?_⟩
  rw [integral_sub ha hb,ea,eb,← integral_prod (fun p ↦ G p.2 p.1) hI]
  unfold a b
  rw [integral_add hI.abs hI]
  ring

theorem integrable_count :
    Integrable (fun ω : Sample E ↦ (ω.1 : ℝ)) (sample Λ) ∧
    ∫ ω, (ω.1 : ℝ) ∂sample Λ = Λ.real univ := by
  have h := campbell Λ (G := fun _ _ ↦ 1) measurable_const
    (τ := fun _ ↦ 0) (fun _ _ _ _ ↦ rfl) (integrable_const 1)
  simpa [total, integral_const] using h

end LSV.Arrows
