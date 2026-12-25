/-
Section 4. Pass from equality for each fixed Borel set to equality of the
whole random probability law on one full-measure set, then remove the
strictly positive tilt. No negative moments are invoked.
-/
module

public import Lane_Rigidity.BandEquality

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Band
open Rigidity
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P Q : Kernel Ω α} [IsMarkovKernel P] [IsMarkovKernel Q]
  {M : Ω → ℝ} {v w : α → ℝ} {s : Set α}

def normal (w : α → ℝ) (p : Measure α) :=
  (ENNReal.ofReal (mass w p univ))⁻¹ • p.withDensity (density w)

theorem UnitFn.normal_apply (hw : UnitFn w) (p : Measure α) [IsProbabilityMeasure p]
    (hs : MeasurableSet s) :
    normal w p s = ENNReal.ofReal (mass w p s) / ENNReal.ofReal (mass w p univ) := by
  rw [normal,smul_apply,smul_eq_mul,withDensity_apply _ hs,ENNReal.div_eq_inv_mul]
  rw [show ENNReal.ofReal (mass w p s) = ∫⁻ x in s, density w x ∂p from
    ofReal_integral_eq_lintegral_ofReal (hw.integrable p).integrableOn (Eventually.of_forall hw.nn)]

theorem UnitFn.normal_prob (hw : UnitFn w) (hp : ∀ x, 0 < w x)
    (p : Measure α) [IsProbabilityMeasure p] : IsProbabilityMeasure (normal w p) := by
  rw [isProbabilityMeasure_iff,hw.normal_apply p MeasurableSet.univ, ENNReal.div_eq_inv_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (hw.mass_pos hp p)).ne'
    ENNReal.ofReal_ne_top

theorem UnitFn.normal_val (hw : UnitFn w) (hp : ∀ x, 0 < w x)
    (p : Measure α) [IsProbabilityMeasure p] (hs : MeasurableSet s)
    {a : ℝ} (he : mass w p s = a * mass w p univ) :
    normal w p s = ENNReal.ofReal a := by
  have hx := hw.mass_pos hp p
  rw [hw.normal_apply p hs,he, mul_comm a, ENNReal.ofReal_mul hx.le, ENNReal.div_eq_inv_mul]
  exact ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top

theorem UnitFn.normal_inverse (hw : UnitFn w) (hp : ∀ x, 0 < w x)
    (p : Measure α) :
    (normal w p).withDensity (fun x => (density w x)⁻¹) =
      (ENNReal.ofReal (mass w p univ))⁻¹ • p := by
  have h₀ : ∀ᵐ x ∂p, density w x ≠ 0 :=
    Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne'
  have h₁ : ∀ᵐ x ∂p, density w x ≠ ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_ne_top
  rw [normal,withDensity_smul_measure,withDensity_inv_same (f := density w) hw.meas.ennreal_ofReal h₀ h₁]

theorem UnitFn.normal_injective (hw : UnitFn w) (hp : ∀ x, 0 < w x)
    {p q : Measure α} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (he : normal w p = normal w q) : p = q := by
  have hh := congrArg (fun r : Measure α => r.withDensity (fun x => (density w x)⁻¹)) he
  simp only [hw.normal_inverse hp] at hh
  have hc := congrArg (fun r : Measure α => r univ) hh
  simp only [smul_apply,smul_eq_mul,measure_univ,mul_one] at hc
  rw [← hc] at hh
  have hx := (ENNReal.ofReal_pos.mpr (hw.mass_pos hp p)).ne'
  have hu := congrArg (fun r : Measure α => ENNReal.ofReal (mass w p univ) • r) hh
  simpa only [smul_smul,ENNReal.mul_inv_cancel hx ENNReal.ofReal_ne_top,one_smul] using hu

def normalKernel (P : Kernel Ω α) [IsMarkovKernel P] {w : α → ℝ} (hw : UnitFn w) :
    Kernel Ω α := by
  refine ⟨fun o => normal w (P o),?_⟩
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [hw.normal_apply _ hs]
  exact ((hw.cells P hs).meas.ennreal_ofReal).div
    ((hw.cells P MeasurableSet.univ).meas.ennreal_ofReal)

/-- Countable determination is only needed for the level space α, not
for the base of the theorem. -/
theorem UnitFn.deterministic [MeasurableSpace.CountablyGenerated α]
    (hw : UnitFn w) (hp : ∀ x, 0 < w x)
    (h : ∀ s : Set α, MeasurableSet s → ∃ a : ℝ,
      mass w (P ∘ₘ μ) s = a * mass w (P ∘ₘ μ) univ ∧
      ∀ᵐ o ∂μ, Band.cells w P s o = a * Band.cells w P univ o) :
    ∀ᵐ o ∂μ, P o = P ∘ₘ μ := by
  let K := normalKernel P hw
  have hK : IsMarkovKernel K := ⟨fun o => hw.normal_prob hp (P o)⟩
  have hq : IsProbabilityMeasure (normal w (P ∘ₘ μ)) := hw.normal_prob hp _
  have hu : ∀ᵐ o ∂μ, K o = normal w (P ∘ₘ μ) := by
    apply kernel_constant
    intro s hs
    obtain ⟨a,ha,ha'⟩ := h s hs
    filter_upwards [ha'] with o ho
    exact (hw.normal_val hp (P o) hs ho).trans (hw.normal_val hp _ hs ha).symm
  exact hu.mono fun _ ho => hw.normal_injective hp ho

theorem Setting.fixed [MeasurableSpace.CountablyGenerated α]
    (h : Setting μ P Q v M) : ∀ᵐ o ∂μ, P o = P ∘ₘ μ ∧ Q o = Q ∘ₘ μ := by
  apply Eventually.and
  · apply h.left.deterministic h.Lpos
    intro s hs
    obtain ⟨p,_,_,h₁,_,he⟩ := h.proportional hs
    exact ⟨p,h₁,he.mono fun _ ho => ho.1⟩
  · apply h.right.deterministic h.Rpos
    intro s hs
    obtain ⟨p,_,_,_,h₂,he⟩ := h.proportional hs
    exact ⟨p,h₂,he.mono fun _ ho => ho.2⟩

theorem Setting.collapse [MeasurableSpace.CountablyGenerated α]
    (h : Setting μ P Q v M) :
    ∃ m : ℝ, 0 < m ∧ (∫⁻ x, density v x ∂(P ∘ₘ μ)) = ENNReal.ofReal m ∧
      (P ∘ₘ μ).withDensity (density v) = ENNReal.ofReal m • (Q ∘ₘ μ) ∧
      ∀ᵐ o ∂μ, P o = P ∘ₘ μ ∧ Q o = Q ∘ₘ μ ∧ M o = m := by
  have he : ∀ᵐ o ∂μ, 0 < M o ∧
      (P ∘ₘ μ).withDensity (density v) = ENNReal.ofReal (M o) • (Q ∘ₘ μ) := by
    filter_upwards [h.fixed,h.bias] with o ho ho'
    rw [← ho.1,← ho.2]
    exact ho'
  obtain ⟨o,ho⟩ := he.exists
  have hp := h.pos
  have hv := h.meas
  have hi := size_bias_moment _ _ hp hv ho.1 ho.2
  refine ⟨M o,ho.1,?_,ho.2,?_⟩
  · have hx := congrArg (fun p : Measure α => p univ) ho.2
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      smul_apply, smul_eq_mul, measure_univ, mul_one] using hx
  · filter_upwards [h.fixed,he] with u hu hu'
    exact ⟨hu.1,hu.2,(size_bias_moment _ _ hp hv hu'.1 hu'.2).2.symm.trans hi.2⟩

end LSV.Band
