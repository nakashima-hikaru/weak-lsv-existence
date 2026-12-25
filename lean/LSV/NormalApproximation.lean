module

public import LSV.NormalExpected
public import LSV.QuantileCoupling

@[expose] public section

/-!
# Lemma 6.1: uniform normal approximation

This proves the martingale estimate for every admissible process, not
just for a fixed set of terminal laws. A deterministic-grid proof of
the heat-test Itô calculation works in arbitrary filtrations.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

universe u
namespace LSV.NormalStep

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {K : I → Ω → ℝ} {ℱ : Filtration I m} {e : ℝ}

/-- The actual law of the terminal value. -/
def SmallJumps.law (_J : SmallJumps K ℱ P e) : ProbabilityMeasure ℝ :=
  ⟨P.map (K 1), inferInstance⟩

lemma SmallJumps.second (J : SmallJumps K ℱ P e) : TerminalLaw.unitSecond J.law := by
  change (∫ x, x^2 ∂P.map (K 1)) = 1
  rw [integral_map (J.mart.integrable 1).aemeasurable
    (measurable_id'.pow_const 2).aestronglyMeasurable]
  have h := J.isometry (show (0:I) ≤ 1 by exact zero_le_one)
  refine (integral_congr_ae ?_).trans (h.trans ?_)
  · filter_upwards [J.start] with ω h0
    simp [h0]
  · simp

lemma SmallJumps.char (J : SmallJumps K ℱ P e) (θ : ℝ) :
    charFun (J.law : Measure ℝ) θ = ∫ ω, heat θ 1 (K 1 ω) ∂P := by
  change charFun (P.map (K 1)) θ = _
  rw [charFun_apply_real, integral_map (J.mart.integrable 1).aemeasurable (by fun_prop)]
  simp only [heat_one]

theorem SmallJumps.char_error (J : SmallJumps K ℱ P e) (he : 0 < e) :
    TerminalLaw.charBound (fun θ ↦ 8 * |θ|^3) e J.law := by
  intro θ
  rw [J.char]
  obtain ⟨H,hI,_,hh⟩ := max_envelope J.mart J.sq
  let F := fun ω ↦ 2 + 16 * θ^2 * H ω
  have hF : Integrable F P := (integrable_const _).add (hI.const_mul _)
  have hA : Integrable (fun ω ↦ heat θ 1 (K 1 ω)) P :=
    (integrable_const (1:ℝ)).mono'
      ((continuous_heat θ 1).comp_aestronglyMeasurable (J.mart.integrable 1).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ heat_norm θ _ le_rfl)
  have hl := (tendsto_const_nhds (x := 8 * |θ|^3 * e) |>.add (h_zero.const_mul (3 * θ^4))).add
    (J.penalty_zero he hF)
  rw [mul_zero, add_zero, add_zero] at hl
  apply ge_of_tendsto hl
  refine Eventually.of_forall fun n ↦ ?_
  obtain ⟨hB,hb⟩ := J.account_mean θ n (size n)
  obtain ⟨hC,hc⟩ := J.total_cost θ n
  have hD := J.penalty_meas hF n
  rw [← hb, ← integral_sub hA hB, ← hc, ← integral_add hC hD]
  apply norm_integral_le_of_norm_le (hC.add hD)
  filter_upwards [hh] with ω hω
  exact terminal_bound K ω θ he n (hω n)

/-- **Lemma 6.1.** The threshold is independent of the probability space,
its filtration, the martingale, and the jump bound below that threshold. -/
theorem uniform_normal {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ e : ℝ, 0 < e → e < δ →
      ∀ {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {K : I → Ω → ℝ} {ℱ : Filtration I m} (J : SmallJumps K ℱ P e),
        TerminalLaw.cost J.law < ε := by
  obtain ⟨δ,hδ,hδ'⟩ := TerminalLaw.uniform_cost (fun θ ↦ 8 * |θ|^3) hε
  refine ⟨δ,hδ,?_⟩
  intro e he he' Ω m P hP K ℱ J
  exact hδ' e he he' J.law J.second (J.char_error he)

end LSV.NormalStep
