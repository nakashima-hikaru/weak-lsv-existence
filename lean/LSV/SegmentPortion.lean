module

public import LSV.SegmentBalance

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval
namespace LSV.Glue.Policy
open Arrows BernsteinGrid BernsteinGrid.Block RateControl
variable {Z E ι : Type} [MeasurableSpace Z] [MeasurableSpace E]
  [MeasurableSpace ι] [Fintype ι] [MeasurableSingletonClass ι] {N : ℕ}
  (p : Coupler Z E ι N)

variable (d : ℕ → I)

/-- The process of segment n, switched off on the entire past and
held constant from its right endpoint on. -/
def portion (n : ℕ) (f : Node N × ι → ℝ → Cloud N → ℝ) (t : I) (ω : RunSpace Z N) :=
  if d n < t then f (p.row n ω) (min (t:ℝ) (d (n+1):ℝ)) (cloud n ω) else 0

variable {d} {n : ℕ} {B : Block ι N} {κ : ℝ} {hκ : 0 < κ}
    {f : Node N × ι → ℝ → Cloud N → ℝ}

variable {t : I}
omit [Fintype ι] [MeasurableSingletonClass ι] in
lemma portion_on (h : d n < t) :
    p.portion d n f t = p.emit n (fun i ↦ f i (min (t:ℝ) (d (n+1):ℝ))) :=
  funext fun _ω ↦ ite_eq_left h

omit [Fintype ι] [MeasurableSingletonClass ι] in
lemma portion_off (h : t ≤ d n) : p.portion d n f t = 0 :=
  funext fun _ω ↦ ite_eq_right h.not_gt

omit [Fintype ι] [MeasurableSingletonClass ι] in
lemma portion_fixed (h₀ : d n < d (n+1)) {s t : I} (hs : d (n+1) ≤ s) (hst : s ≤ t) :
    p.portion d n f s = p.portion d n f t := by
  have h := h₀.trans_le hs
  rw [p.portion_on h,p.portion_on (h.trans_le hst),
    min_eq_right (show (d (n+1):ℝ) ≤ s from hs),
    min_eq_right (show (d (n+1):ℝ) ≤ t from hs.trans hst)]

theorem portion_visible (hn : n < p.schedule.steps)
    (hf : ∀ i t, Measurable[history Prod.fst t] (f i t)) (t : I) :
    Measurable[p.delayed d t] (p.portion d n f t) := by
  rcases lt_or_ge (d n) t with h|h
  · rw [p.portion_on h]
    refine (p.emit_meas n (t:ℝ) (fun i ↦ ?_)).mono
      (sup_le (p.past_in d hn.le h.le) (p.current_in d hn h)) le_rfl
    exact (hf i _).mono ((history Prod.fst).mono (min_le_left _ _)) le_rfl
  · rw [p.portion_off h];exact measurable_const

theorem portion_int (hn : n < p.schedule.steps) (hr : p.family n = B.rows hκ)
    (hf : ∀ i t, Measurable (f i t))
    (hi : ∀ i t, Integrable (f i t) (B.law i.2)) (t : I) :
    Integrable (p.portion d n f t) p.full := by
  rcases lt_or_ge (d n) t with h|h
  · rw [p.portion_on h]
    exact (p.emit_cond hn hr (fun i ↦ hf i _) (fun i ↦ hi i _)).1
  · rw [p.portion_off h];exact integrable_zero _ _ _

end LSV.Glue.Policy
