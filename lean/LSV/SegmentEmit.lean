module

public import LSV.SegmentDelayed
public import LSV.SegmentJoinTest
public import Lane_Identification.GridTape

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval
namespace LSV.Glue.Policy
open Arrows BernsteinGrid BernsteinGrid.Block RateControl
variable {Z E ι : Type} [MeasurableSpace Z] [MeasurableSpace E]
  [MeasurableSpace ι] [Fintype ι] [MeasurableSingletonClass ι] {N : ℕ}
  (p : Coupler Z E ι N)

/-- Evaluate a family on the current cloud, selected by the starting row. -/
def emit (n : ℕ) (f : Node N × ι → Cloud N → ℝ) (ω : RunSpace Z N) :=
  f (p.row n ω) (cloud n ω)

theorem emit_meas (n : ℕ) {f : Node N × ι → Cloud N → ℝ}
    (s : ℝ) (hf : ∀ i, Measurable[history Prod.fst s] (f i)) :
    Measurable[p.past n ⊔ incoming n s] (p.emit n f) := by
  have h : @Measurable (Cloud N × (Node N × ι)) ℝ
      ((history (Prod.fst : Arrow N → ℝ) s).prod inferInstance) _ (fun z ↦ f z.2 z.1) :=
    @measurable_from_prod_countable_left _ _ _ (history Prod.fst s) _ _ _ _ _ hf
  have hx : @Measurable (RunSpace Z N) (Cloud N)
      (p.past n ⊔ incoming n s) (history Prod.fst s) (cloud n) :=
    measurable_iff_comap_le.mpr le_sup_right
  exact h.comp (hx.prodMk ((Branch.row_past p n).mono le_sup_left le_rfl))

variable {n : ℕ} {B : Block ι N} {κ : ℝ} {hκ : 0 < κ}

theorem emit_cond (hn : n < p.schedule.steps) (hr : p.family n = B.rows hκ)
    {f : Node N × ι → Cloud N → ℝ} (hf : ∀ i, Measurable (f i))
    (hi : ∀ i, Integrable (f i) (B.law i.2)) :
    Integrable (p.emit n f) p.full ∧
    p.full[p.emit n f | p.past n] =ᵐ[p.full]
      (fun ω ↦ ∫ z, f (p.row n ω) z ∂B.law (p.row n ω).2) := by
  let ψ (r : Node N × ι) (z : ℝ × Segment N) := f r z.2.1
  have hm (r) : Measurable (ψ r) := (hf r).comp measurable_snd.fst
  have hi' (r) : Integrable (ψ r) (p.family n r : Measure (ℝ × Segment N)) := by
    rw [hr]
    exact (B.cloud_law r.2 r.1 hκ).integrable_comp_of_integrable (hi r)
  have h := Identification.segment_by_row p hn ψ hm hi'
  refine ⟨h.1,h.2.trans (ae_of_all _ fun ω ↦ ?_)⟩
  dsimp only
  rw [hr,← (B.cloud_law (p.row n ω).2 (p.row n ω).1 hκ).map_eq,
    integral_map measurable_snd.fst.aemeasurable (hf _).aestronglyMeasurable]

theorem emit_equal (hn : n < p.schedule.steps) (hr : p.family n = B.rows hκ)
    {f g : Node N × ι → Cloud N → ℝ}
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hi : ∀ i, Integrable (f i) (B.law i.2)) (hj : ∀ i, Integrable (g i) (B.law i.2))
    (he : ∀ i, (∫ z, f i z ∂B.law i.2) = ∫ z, g i z ∂B.law i.2)
    {A : Set (RunSpace Z N)} (hA : MeasurableSet[p.past n] A) :
    (∫ ω in A, p.emit n f ω ∂p.full) = ∫ ω in A, p.emit n g ω ∂p.full := by
  obtain ⟨hi',hf'⟩ := p.emit_cond hn hr hf hi
  obtain ⟨hj',hg'⟩ := p.emit_cond hn hr hg hj
  rw [← setIntegral_condExp (Branch.past_le p n) hi' hA,
    ← setIntegral_condExp (Branch.past_le p n) hj' hA]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hf',hg'] with ω h1 h2
  exact h1.trans ((he (p.row n ω)).trans h2.symm)

end LSV.Glue.Policy
