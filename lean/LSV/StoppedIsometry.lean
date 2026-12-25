module

public import PaperLib.Probability.SkorokhodSpace.AldousModulus
public import Mathlib.Probability.Martingale.OptionalSampling
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# §7. Finite stopping and the bracket isometry

The deterministic unit interval index below is rescaled time. No regular
augmentation is needed for bounded, finite-range stopping times.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace LSV.GridStop

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration I m} {τ τ' : Ω → I} {M A : I → Ω → ℝ}

lemma finite_countable (hτ : IsFiniteStoppingTimeOn ℱ τ) :
    (Set.range fun ω ↦ (τ ω : WithTop I)).Countable :=
  ((hτ.finite_range.image (fun v : I ↦ (v : WithTop I))).subset (by
    rintro _ ⟨ω, rfl⟩
    exact ⟨τ ω, ⟨ω, rfl⟩, rfl⟩)).countable

omit m in
lemma finite_le_one (τ : Ω → I) (ω : Ω) :
    (τ ω : WithTop I) ≤ ((1 : I) : WithTop I) :=
  WithTop.coe_le_coe.mpr (τ ω).property.2

lemma sample_terminal (hM : Martingale M ℱ P) (hτ : IsFiniteStoppingTimeOn ℱ τ) :
    (fun ω ↦ M (τ ω) ω) =ᵐ[P] P[M 1 | hτ.isStoppingTime.measurableSpace] :=
  hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range hτ.isStoppingTime
    (finite_le_one τ) (finite_countable hτ)

lemma sample_integrable (hM : Martingale M ℱ P) (hτ : IsFiniteStoppingTimeOn ℱ τ) :
    Integrable (fun ω ↦ M (τ ω) ω) P :=
  integrable_condExp.congr (sample_terminal hM hτ).symm

lemma sample_expectation (hM : Martingale M ℱ P) (hτ : IsFiniteStoppingTimeOn ℱ τ) :
    (∫ ω, M (τ ω) ω ∂P) = ∫ ω, M 1 ω ∂P := by
  rw [integral_congr_ae (sample_terminal hM hτ),
    integral_condExp (hτ.isStoppingTime.measurableSpace_le_of_le (finite_le_one τ))]

lemma sample_later (hM : Martingale M ℱ P) (hτ : IsFiniteStoppingTimeOn ℱ τ)
    (hτ' : IsFiniteStoppingTimeOn ℱ τ') (hle : τ ≤ τ') :
    (fun ω ↦ M (τ ω) ω) =ᵐ[P] P[fun ω ↦ M (τ' ω) ω | hτ.isStoppingTime.measurableSpace] :=
  hM.stoppedValue_ae_eq_condExp_of_le_of_countable_range hτ'.isStoppingTime
    hτ.isStoppingTime (fun ω ↦ WithTop.coe_le_coe.mpr (hle ω)) (finite_le_one τ')
    (finite_countable hτ') (finite_countable hτ)

lemma sample_sq (hA : Martingale (fun t ω ↦ (M t ω)^2 - A t ω) ℱ P)
    (hτ : IsFiniteStoppingTimeOn ℱ τ) (hI : Integrable (fun ω ↦ A (τ ω) ω) P) :
    Integrable (fun ω ↦ (M (τ ω) ω)^2) P := by
  simpa [Pi.add_def, sub_add_cancel] using (sample_integrable hA hτ).add hI

lemma sample_cross (hM : Martingale M ℱ P)
    (hA : Martingale (fun t ω ↦ (M t ω)^2 - A t ω) ℱ P)
    (hτ : IsFiniteStoppingTimeOn ℱ τ) (hτ' : IsFiniteStoppingTimeOn ℱ τ')
    (hle : τ ≤ τ') (hI : Integrable (fun ω ↦ A (τ ω) ω) P)
    (hJ : Integrable (fun ω ↦ A (τ' ω) ω) P) :
    Integrable (fun ω ↦ M (τ ω) ω * M (τ' ω) ω) P ∧
    (∫ ω, M (τ ω) ω * M (τ' ω) ω ∂P) = ∫ ω, (M (τ ω) ω)^2 ∂P := by
  have h1 := sample_integrable hM hτ
  have h2 := sample_integrable hM hτ'
  have h3 := (memLp_two_iff_integrable_sq h1.aestronglyMeasurable).2 (sample_sq hA hτ hI)
  have h4 := (memLp_two_iff_integrable_sq h2.aestronglyMeasurable).2 (sample_sq hA hτ' hJ)
  have h5 := h3.integrable_mul h4
  refine ⟨h5, ?_⟩
  have hce := sample_later hM hτ hτ' hle
  have hm : AEStronglyMeasurable[hτ.isStoppingTime.measurableSpace]
      (fun ω ↦ M (τ ω) ω) P := ⟨_, stronglyMeasurable_condExp, hce⟩
  have eq := condExp_mul_of_aestronglyMeasurable_left hm h5 h2
  change (∫ ω, ((fun ω ↦ M (τ ω) ω) * (fun ω ↦ M (τ' ω) ω)) ω ∂P) = _
  rw [← integral_condExp (hτ.isStoppingTime.measurableSpace_le_of_le (finite_le_one τ)),
      integral_congr_ae eq]
  apply integral_congr_ae
  filter_upwards [hce] with ω hω
  simp only [Pi.mul_apply, ← hω, pow_two]

/-- Optional isometry at the stopping times needed for the finite form of Aldous.
The hypotheses are martingales at deterministic times and integrability of
the cumulative bracket at the sampled times, not an isometry at those times. -/
theorem sample_isometry (hM : Martingale M ℱ P)
    (hA : Martingale (fun t ω ↦ (M t ω)^2 - A t ω) ℱ P)
    (hτ : IsFiniteStoppingTimeOn ℱ τ) (hτ' : IsFiniteStoppingTimeOn ℱ τ')
    (hle : τ ≤ τ') (hI : Integrable (fun ω ↦ A (τ ω) ω) P)
    (hJ : Integrable (fun ω ↦ A (τ' ω) ω) P) :
    Integrable (fun ω ↦ (M (τ' ω) ω - M (τ ω) ω)^2) P ∧
    (∫ ω, (M (τ' ω) ω - M (τ ω) ω)^2 ∂P) = ∫ ω, A (τ' ω) ω - A (τ ω) ω ∂P := by
  have h1 := sample_sq hA hτ hI
  have h2 := sample_sq hA hτ' hJ
  obtain ⟨h3,h4⟩ := sample_cross hM hA hτ hτ' hle hI hJ
  have heq := (sample_expectation hA hτ).trans (sample_expectation hA hτ').symm
  rw [integral_sub h1 hI, integral_sub h2 hJ] at heq
  have haux : (fun ω ↦ (M (τ' ω) ω - M (τ ω) ω)^2) =
      (fun ω ↦ ((M (τ' ω) ω)^2 + (M (τ ω) ω)^2) - 2 * (M (τ ω) ω * M (τ' ω) ω)) := by
    ext ω
    ring
  rw [show (∫ ω, (M (τ' ω) ω - M (τ ω) ω)^2 ∂P) =
      (∫ ω, ((M (τ' ω) ω)^2 + (M (τ ω) ω)^2) - 2 * (M (τ ω) ω * M (τ' ω) ω) ∂P)
      from congrArg (integral P) haux, haux]
  refine ⟨(h2.add h1).sub (h3.const_mul _), ?_⟩
  have hsum : Integrable (fun ω ↦ (M (τ' ω) ω)^2 + (M (τ ω) ω)^2) P :=
    h2.add h1
  rw [integral_sub hsum (h3.const_mul 2), integral_add h2 h1,
      integral_const_mul, h4, integral_sub hJ hI]
  linarith

end LSV.GridStop
