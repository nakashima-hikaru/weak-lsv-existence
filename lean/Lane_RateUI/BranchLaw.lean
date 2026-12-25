module

public import LSV.SegmentChain
public import LSV.GridPairLaw
public import LSV.GridTransitions

@[expose] public section

/-! Conditional transition law under the final probability, before any
averaging over the initial node of a segment. All equalities are weighted
by the mass of the initial row, so no nonzero-atom hypothesis is needed. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl

open LSV.Glue LSV.BernsteinGrid

namespace Branch

variable {Z E H S ι : Type*} [MeasurableSpace Z] [MeasurableSpace E]
  [MeasurableSpace H] [MeasurableSpace S] [MeasurableSpace ι]
  [Fintype ι] [MeasurableSingletonClass ι] [StandardBorelSpace S] [Nonempty S]

section General
variable (p : Policy Z E H S ι)

omit [Fintype ι] [MeasurableSingletonClass ι] [StandardBorelSpace S] [Nonempty S] in
lemma past_le (j : ℕ) :
    p.past j ≤ (inferInstance : MeasurableSpace (Space Z H S)) :=
  measurable_iff_comap_le.mp
    ((p.view_meas j).comp (measurable_fst.comp (stepView_meas p.blank j)))

omit [Fintype ι] [MeasurableSingletonClass ι] [StandardBorelSpace S] [Nonempty S] in
lemma row_past (j : ℕ) : Measurable[p.past j] (p.row j) :=
  (p.label_meas j).comp (comap_measurable (p.observed j))

omit [Fintype ι] [MeasurableSingletonClass ι] [StandardBorelSpace S] [Nonempty S] in
lemma row_meas (j : ℕ) : Measurable (p.row j) :=
  (row_past p j).mono (past_le p j) le_rfl

omit [StandardBorelSpace S] [Nonempty S] in
lemma selected_meas (j : ℕ) : Measurable (fun ω : Space Z H S => ω.2.2 j) :=
  (measurable_pi_apply j).comp measurable_snd.snd

theorem event {j : ℕ} (hj : j < p.schedule.steps) (i : ι) {D : Set S}
    (hD : MeasurableSet D) :
    p.full.real ({ω | p.row j ω = i} ∩ {ω | ω.2.2 j ∈ D}) =
      p.full.real {ω | p.row j ω = i} * (p.family j i : Measure (ℝ × S)).real
        (Prod.snd ⁻¹' D) := by
  let A := {ω | p.row j ω = i}
  let B := {ω : Space Z H S | ω.2.2 j ∈ D}
  let g := D.indicator (fun _ => (1:ℝ))
  let ψ : ℝ × S → ℝ := g ∘ Prod.snd
  have hA : MeasurableSet[p.past j] A := (row_past p j) (measurableSet_singleton i)
  have hB : MeasurableSet B := selected_meas j hD
  have hψ : Measurable ψ := (measurable_const.indicator hD).comp measurable_snd
  have hI (r : ι) : Integrable ψ (p.family j r : Measure (ℝ × S)) := by
    exact (integrable_const (1:ℝ)).indicator (measurable_snd hD)
  let f (ω : Space Z H S) := ψ (p.increment j ω,ω.2.2 j)
  have hh : Integrable f p.full ∧ p.full[f | p.past j] =ᵐ[p.full]
      (fun ω => ∫ a, ψ a ∂(p.family j (p.row j ω) : Measure (ℝ × S))) :=
    p.segment hj hψ hI
  have he : (∫ ω in A, f ω ∂p.full) = p.full.real (A ∩ B) := by
    change (∫ ω in A, B.indicator (fun _ => (1:ℝ)) ω ∂p.full) = _
    rw [setIntegral_indicator hB,setIntegral_const,smul_eq_mul,mul_one]
  have hq : (∫ a, ψ a ∂(p.family j i : Measure (ℝ × S))) =
      (p.family j i : Measure (ℝ × S)).real (Prod.snd ⁻¹' D) := by
    change (∫ a, (Prod.snd ⁻¹' D).indicator (fun _ => (1:ℝ)) a
      ∂(p.family j i : Measure (ℝ × S))) = _
    rw [integral_indicator (measurable_snd hD),setIntegral_const,smul_eq_mul,mul_one]
  have hx : p.full[f | p.past j] =ᵐ[p.full.restrict A]
      (fun _ => (p.family j i : Measure (ℝ × S)).real (Prod.snd ⁻¹' D)) := by
    filter_upwards [ae_restrict_of_ae hh.2,ae_restrict_mem (past_le p j _ hA)] with ω hw hω
    rw [hw,show p.row j ω = i from hω,hq]
  change p.full.real (A ∩ B) = p.full.real A * _
  rw [←he,←setIntegral_condExp (past_le p j) hh.1 hA,
    integral_congr_ae hx,setIntegral_const,smul_eq_mul]

end General
end Branch
end LSV.RateControl
