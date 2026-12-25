/-
§8. Two elementary bridges: replacing a measurable conditional
mean by an almost-everywhere equal Borel version, and retaining a
subsequence of the common factor approximations.
-/
module

public import Lane_Rigidity.ApproxInputs

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology unitInterval BoundedContinuousFunction

namespace LSV.GridKernel
open Young BernsteinGrid RigidityGrid RateControl RateApprox GridStop

theorem change_mean {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {v d a m m' : E → ℝ} (h : Means μ v d a m)
    (hm : Measurable m') (he : m =ᵐ[μ] m') :
    Means μ v d a m' := by
  refine ⟨h.measurable_A,hm,h.integrable_A,h.integrable_m.congr he,?_,?_,?_,?_⟩
  · filter_upwards [he,h.positive_m] with x hx hv
    exact hx ▸ hv
  · filter_upwards [he,h.factor] with x hx hv
    rw [← hx,hv]
  · intro δ
    refine Eq.trans ?_ ((h.test_v δ).trans ?_)
    · apply integral_congr_ae
      filter_upwards [he] with x hx
      simp only [indicator_apply,mem_ofPred_eq,hx]
    · apply integral_congr_ae
      filter_upwards [he] with x hx
      simp only [indicator_apply,mem_ofPred_eq,hx]
  · intro L
    refine Eq.trans ?_ ((h.test_d L).trans ?_)
    · apply integral_congr_ae
      filter_upwards [he] with x hx
      simp only [indicator_apply,mem_ofPred_eq,hx]
    · apply integral_congr_ae
      filter_upwards [he] with x hx
      simp only [indicator_apply,mem_ofPred_eq,hx]

def retainedSteps {Z : Type*} [MeasurableSpace Z] {Q : Measure Z}
    (S : Steps Q) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : Steps Q where
  v := S.v
  step := fun j => S.step (φ j)
  measurable_v := S.measurable_v
  measurable_step := fun j => S.measurable_step (φ j)
  positive_v := S.positive_v
  positive_step := fun j => S.positive_step (φ j)
  step_int := fun j => S.step_int (φ j)
  section_int := fun j => S.section_int (φ j)
  target_int := S.target_int
  limit := S.limit.mono fun _ hv => hv.comp hφ

end LSV.GridKernel
