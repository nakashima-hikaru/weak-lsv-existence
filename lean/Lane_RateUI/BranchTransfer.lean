module

public import Lane_RateUI.BranchMass

@[expose] public section

/-! Null events in a selected segment are null under the final law.
This includes properties of the full pair, not only of the cloud.
The initial row may itself have probability zero. -/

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



theorem segment_cut {j : ℕ} (hj : j < p.schedule.steps) (i : ι) {ψ : ℝ × S → ℝ}
    (hψ : Measurable ψ) (hi : ∀ r, Integrable ψ (p.family j r : Measure (ℝ × S))) :
    (∫ ω in {ω | p.row j ω = i}, ψ (p.increment j ω,ω.2.2 j) ∂p.full) =
      p.full.real {ω | p.row j ω = i} * ∫ a, ψ a ∂(p.family j i : Measure (ℝ × S)) := by
  let A := {ω | p.row j ω = i}
  let f (ω : Space Z H S) := ψ (p.increment j ω,ω.2.2 j)
  have hm : MeasurableSet[p.past j] A := (row_past p j) (measurableSet_singleton i)
  have h := p.segment hj hψ hi
  have he : p.full[f | p.past j] =ᵐ[p.full.restrict A]
      (fun _ => ∫ a, ψ a ∂(p.family j i : Measure (ℝ × S))) := by
    filter_upwards [ae_restrict_of_ae h.2,ae_restrict_mem (past_le p j _ hm)] with ω hw hω
    rw [hw,show p.row j ω = i from hω]
  change (∫ ω in A, f ω ∂p.full) = _
  rw [← setIntegral_condExp (past_le p j) h.1 hm,integral_congr_ae he,
    setIntegral_const,smul_eq_mul]

theorem full_ae {j : ℕ} (hj : j < p.schedule.steps) {P : ι → ℝ × S → Prop}
    (h : ∀ i, ∀ᵐ a ∂(p.family j i : Measure (ℝ × S)), P i a) :
    ∀ᵐ ω ∂p.full, P (p.row j ω) (p.increment j ω,ω.2.2 j) := by
  have hi : ∀ᵐ ω ∂p.full, ∀ i, p.row j ω = i → P i (p.increment j ω,ω.2.2 j) := by
    rw [ae_all_iff]
    intro i
    let A := {ω | p.row j ω = i}
    have hA : MeasurableSet A := row_meas p j (measurableSet_singleton i)
    obtain ⟨D,hD,hM,hN⟩ := exists_measurable_superset_of_null (ae_iff.mp (h i))
    let ψ := D.indicator (fun _ => (1:ℝ))
    have hψ : Measurable ψ := measurable_const.indicator hM
    have hI (r : ι) : Integrable ψ (p.family j r : Measure (ℝ × S)) :=
      (integrable_const _).indicator hM
    have h₀ := segment_cut p hj i hψ hI
    have h' : (∫ a, ψ a ∂(p.family j i : Measure (ℝ × S))) = 0 := by
      rw [show ψ = D.indicator (fun _ => (1:ℝ)) from rfl,integral_indicator hM,
        setIntegral_const,measureReal_def,hN,ENNReal.toReal_zero,zero_smul]
    rw [h',mul_zero] at h₀
    let f (ω : Space Z H S) := ψ (p.increment j ω,ω.2.2 j)
    have hp : 0 ≤ᵐ[p.full.restrict A] f :=
      Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hz := (integral_eq_zero_iff_of_nonneg_ae hp (p.segment hj hψ hI).1.restrict).mp h₀
    apply (ae_restrict_iff' hA).mp
    filter_upwards [hz] with ω hw
    by_contra hn
    exact one_ne_zero ((Set.indicator_of_mem (hD hn) (fun _ => (1:ℝ))).symm.trans hw)
  exact hi.mono (fun ω hw => hw _ rfl)

end General

open LSV.BernsteinGrid.Block
variable {N : ℕ} (p : Policy Z E H (Segment N) (Node N × ι))
  {j : ℕ} {B : Block ι N} {κ : ℝ} {hκ : 0 < κ}

theorem cloud_ae (hj : j < p.schedule.steps) (hr : p.family j = B.rows hκ)
    {P : Node N → ι → Cloud N → Prop}
    (h : ∀ i k₀, ∀ᵐ ω ∂B.law i, P k₀ i ω) :
    ∀ᵐ ω ∂p.full, P (p.row j ω).1 (p.row j ω).2 (ω.2.2 j).1 := by
  refine full_ae p hj (P:=fun r a => P r.1 r.2 a.2.1) ?_
  rintro ⟨k₀,i⟩
  rw [hr]
  exact (B.cloud_law i k₀ hκ).quasiMeasurePreserving.ae (h i k₀)

end Branch
end LSV.RateControl
