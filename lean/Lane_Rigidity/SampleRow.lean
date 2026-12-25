/-
Section 8. The completion in the construction of the limiting basis
does not change the disintegrated conditional law at all. Indeed the
whole occupation measure (not just its two projections) is identical.
-/
module

public import Lane_Flux.RealizedInput
public import Lane_Rigidity.ProjectedRows

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology unitInterval

namespace LSV.GridKernel
open Young BernsteinGrid RigidityGrid RateControl RateApprox GridStop ProductMeasure

theorem limitRow_preserving {Z E F : Type*} [MeasurableSpace Z] [MeasurableSpace E]
    [MeasurableSpace F] {qZ : Measure Z} {P : Measure E} {Q : Measure F}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {p : E → F}
    (S : Steps qZ) (hp : MeasurePreserving p P Q)
    {b : F → Z} (hb : Measurable b) {U : F × ℝ → ℝ} (hU : Measurable U) :
    limitRow S P (b ∘ p) (U ∘ Prod.map p id) = limitRow S Q b U := by
  have he := hp.prod (MeasurePreserving.id dt₁)
  have hj : joint S P (b ∘ p) (U ∘ Prod.map p id) = joint S Q b U := by
    unfold joint
    rw [← he.map_eq,Measure.map_map ((measurable_snd.prodMk hU).prodMk
      (limitLabel_meas S hb)) he.measurable]
    rfl
  unfold limitRow
  congr 1

open LSV.Statement LSV.RateControl.Input
variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
    {C : Encoding N M}

theorem realizedRow_eq (f : Feed C) (ν : Joint d r) :
    realizedRow f ν = limitRow f.sequence (ν : Measure (Sample d r))
      Prod.snd (pathSpot Dyadic.time) := by
  have h := limitRow_preserving f.sequence (sample_preserving ν)
    (b := Prod.snd) measurable_snd (U := pathSpot Dyadic.time)
    (pathSpot_meas Dyadic.time_meas)
  have he : gridView (S := basis ν) (LSV.RateControl.Input.price ν) =
      (pathSpot Dyadic.time) ∘ Prod.map (LSV.RateControl.Input.sample ν) id := rfl
  unfold realizedRow
  rw [he]
  exact h

end LSV.GridKernel
