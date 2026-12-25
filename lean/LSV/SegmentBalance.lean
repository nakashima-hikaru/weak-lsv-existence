module

public import LSV.SegmentEmit

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval
namespace LSV.Glue.Policy
open Arrows BernsteinGrid BernsteinGrid.Block RateControl
variable {Z E ι : Type} [MeasurableSpace Z] [MeasurableSpace E]
  [MeasurableSpace ι] [Fintype ι] [MeasurableSingletonClass ι] {N : ℕ}
  (p : Coupler Z E ι N)

variable {n : ℕ} {B : Block ι N} {κ : ℝ} {hκ : 0 < κ}

/-- Balance survives conditioning by both completed segments and the
physical-time history of incoming points. It is not enlarged to a
sigma-field revealing the normal shock within the segment. -/
theorem emit_balance (hn : n < p.schedule.steps) (hr : p.family n = B.rows hκ)
    {f g : Node N × ι → Cloud N → ℝ}
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hi : ∀ i, Integrable (f i) (B.law i.2)) (hj : ∀ i, Integrable (g i) (B.law i.2))
    {s : ℝ}
    (he : ∀ i A, MeasurableSet[history Prod.fst s] A →
      (∫ z in A, f i z ∂B.law i.2) = ∫ z in A, g i z ∂B.law i.2)
    {S : Set (RunSpace Z N)} (hS : MeasurableSet[p.past n ⊔ incoming n s] S) :
    (∫ ω in S, p.emit n f ω ∂p.full) = ∫ ω in S, p.emit n g ω ∂p.full := by
  have hf' := (p.emit_cond hn hr hf hi).1
  have hg' := (p.emit_cond hn hr hg hj).1
  refine join_test (Branch.past_le p n) (incoming_le n s) hf' hg' ?_ S hS
  rintro A _ hA ⟨D,hD,rfl⟩
  have hm := (history Prod.fst).le s D hD
  have hc := hm.preimage (cloud_meas (Z:=Z) n)
  have e := p.emit_equal hn hr (f:=fun i ↦ D.indicator (f i)) (g:=fun i ↦ D.indicator (g i))
    (fun i ↦ (hf i).indicator hm) (fun i ↦ (hg i).indicator hm)
    (fun i ↦ (hi i).indicator hm) (fun i ↦ (hj i).indicator hm)
    (fun i ↦ by rw [integral_indicator hm,integral_indicator hm,he i D hD]) hA
  rw [inter_comm,← Measure.restrict_restrict hc, ← integral_indicator hc, ← integral_indicator hc]
  exact e

end LSV.Glue.Policy
