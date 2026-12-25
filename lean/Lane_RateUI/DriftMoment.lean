module

public import LSV.GridTight

@[expose] public section

/-! §7 (gridmass) to (driftL2), in the unit-time convention of GridStop. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration I m} {X : Ω → SkorokhodD01}

theorem drift_L2 (D : Dynamics P ℱ X) :
    Integrable (fun ω ↦ (clock (D.d ω) 1)^2) P ∧
    (∫ ω, (clock (D.d ω) 1)^2 ∂P) ≤
      4 * (∫ z, Function.uncurry D.d z ∂rateLaw P) + 2 := by
  have h₀ := isFiniteStoppingTimeOn_const ℱ 0
  have h₁ := isFiniteStoppingTimeOn_const ℱ 1
  have h01 : (fun _ : Ω ↦ (0:I)) ≤ (fun _ ↦ (1:I)) := fun _ ↦ zero_le_one
  have hd : Integrable (fun ω ↦ clock (D.d ω) 1) P :=
    sampled_clock_integrable D.integrable_d h₁
  have hi := (charge_mean D h₀ h₁ h01)
  have hm : Integrable (fun ω ↦ (D.M 1 ω - D.M 0 ω)^2) P :=
    (sample_isometry D.mart D.square h₀ h₁ h01
      (sampled_clock_integrable D.integrable_a h₀)
      (sampled_clock_integrable D.integrable_a h₁)).1
  have hz (ω : Ω) : diffClock D.d (fun _ ↦ 0) (fun _ ↦ 1) ω = clock (D.d ω) 1 := by
    simp [diffClock, clock]
  have hx : (∫ ω, (D.M 1 ω - D.M 0 ω)^2 ∂P) ≤ 2 * ∫ ω, clock (D.d ω) 1 ∂P := by
    have h := hi.2
    simp only [charge, hz] at h
    rw [integral_add hm hd] at h
    linarith
  have hdom : ∀ᵐ ω ∂P, (clock (D.d ω) 1)^2 ≤ 2 * (D.M 1 ω - D.M 0 ω)^2 + 2 := by
    filter_upwards [D.increment, D.bounded] with ω hx' hb
    have h0 : clock (D.d ω) 0 = 0 := by simp [clock]
    have hab : (X ω 1 - X ω 0)^2 ≤ 1 := by
      have h₁ := hb 1
      have h₂ := hb 0
      rw [Set.mem_Icc] at h₁ h₂
      nlinarith
    rw [hx',hx',h0]
    nlinarith [sq_nonneg (clock (D.d ω) 1 + 2 * (X ω 1 - X ω 0))]
  have hi' : Integrable (fun ω ↦ 2 * (D.M 1 ω - D.M 0 ω)^2 + 2) P :=
    (hm.const_mul 2).add (integrable_const 2)
  have hL : Integrable (fun ω ↦ (clock (D.d ω) 1)^2) P := by
    apply hi'.mono' (hd.aestronglyMeasurable.pow 2)
    filter_upwards [hdom] with ω hw
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (clock (D.d ω) 1))] using hw
  refine ⟨hL, (integral_mono_ae hL hi' hdom).trans ?_⟩
  rw [integral_add (hm.const_mul 2) (integrable_const 2),integral_const_mul,
    integral_const,probReal_univ, one_smul, rateLaw, integral_prod _ D.integrable_d]
  change 2 * _ + 2 ≤ 4 * (∫ ω, clock (D.d ω) 1 ∂P) + 2
  linarith

end LSV.RateControl
