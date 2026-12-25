module

public import LSV.GridMoments
public import PaperLib.Probability.SkorokhodSpace.Convergence

@[expose] public section

/-!
# §7. From uniform rate tails to tightness of the grid paths

Real-valued paths in the J₁ topology. Upstream PaperLib supplies the
finite-stopping-time Aldous criterion; this module discharges that criterion
from the grid martingales and the drift tail estimate (rateUI).
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace LSV.GridStop

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  {ℱ : (i : ι) → Filtration I (inferInstance : MeasurableSpace (Ω i))}
  {X : (i : ι) → Ω i → SkorokhodD01}

/-- Arbitrarily small simultaneous L¹ drift tails on the rescaled product. -/
def RateUI (D : ∀ i, Dynamics (P i) (ℱ i) (X i)) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ K : ℝ, 0 < K ∧
    ∀ i, (∫ ω, rateTail ((D i).d ω) K ∂P i) ≤ e

/-- §7 before pathlimit: tightness, not yet continuity of all limit laws. -/
theorem tight_grid (D : ∀ i, Dynamics (P i) (ℱ i) (X i)) (hui : RateUI D) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i)) := by
  apply isTightMeasureSet_skorokhodD01_of_aldous_finite (ℱ := ℱ) (P := P) (X := X)
    (fun i ↦ (D i).paths) (fun i ↦ (D i).adapted)
  · intro η hη
    refine ⟨1, zero_le_one, fun i ↦ ?_⟩
    suffices (P i) {ω | 1 < supAbsFunctional (X i ω)} = 0 by rw [this]; exact hη.le
    apply nonpos_iff_eq_zero.mp
    rw [← measure_empty (μ := P i)]
    apply measure_mono_ae
    filter_upwards [(D i).bounded] with ω hw
    intro hω
    exact False.elim ((not_lt_of_ge (supAbsFunctional_le (f := X i ω)
      (fun t ↦ by rw [abs_of_nonneg (hw t).1]; exact (hw t).2))) hω)
  · intro ε he η hη
    have hpos := threshold_pos he
    let e := threshold ε * η / 6
    have he' : 0 < e := by unfold e; positivity
    obtain ⟨K,hK,huiK⟩ := hui e he'
    refine ⟨e / K, div_pos he' hK, ?_⟩
    intro i τ hτ θ hθ hsmall
    let τ' : Ω i → I := fun ω ↦
      ⟨min 1 ((τ ω : ℝ) + θ), le_min zero_le_one (add_nonneg (τ ω).2.1 hθ), min_le_left _ _⟩
    have hτ' : IsFiniteStoppingTimeOn (ℱ i) τ' :=
      isFiniteStoppingTimeOn_min_add_const zero_le_one (ℱ i) hτ hθ
    have hle : τ ≤ τ' := fun ω ↦
      le_min (τ ω).property.2 (le_add_of_nonneg_right hθ)
    have hlen : ∀ ω, (τ' ω:ℝ) - (τ ω:ℝ) ≤ θ := by
      intro ω
      rw [sub_le_iff_le_add, add_comm θ]
      exact min_le_right _ _
    apply le_of_mul_le_mul_left _ hpos
    refine (increment_probability (D i) hτ hτ' hle hlen hK.le he).trans ?_
    have hk := (le_div_iff₀ hK).1 hsmall
    rw [mul_comm θ K] at hk
    change 3 * _ ≤ _
    have hb := huiK i
    unfold e at hk hb
    linarith

end LSV.GridStop
