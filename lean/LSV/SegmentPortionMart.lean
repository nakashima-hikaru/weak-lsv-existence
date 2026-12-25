module

public import LSV.SegmentPortion

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval
namespace LSV.Glue.Policy
open Arrows BernsteinGrid BernsteinGrid.Block RateControl
variable {Z E ι : Type} [MeasurableSpace Z] [MeasurableSpace E]
  [MeasurableSpace ι] [Fintype ι] [MeasurableSingletonClass ι] {N : ℕ}
  (p : Coupler Z E ι N)

variable {d : ℕ → I} {n : ℕ} {B : Block ι N} {κ : ℝ} {hκ : 0 < κ}
    {f : Node N × ι → ℝ → Cloud N → ℝ}

theorem portion_initial (hn : n < p.schedule.steps) (hr : p.family n = B.rows hκ)
    (hs : d n < d (n+1))
    (hm : ∀ i, Martingale (f i) (history Prod.fst) (B.law i.2))
    (hz : ∀ i, ∀ᵐ ω ∂B.law i.2, f i (d n) ω = 0)
    {A : Set (RunSpace Z N)} (hA : MeasurableSet[p.past n] A) (t : I) :
    (∫ ω in A, p.portion d n f t ω ∂p.full) = 0 := by
  rcases lt_or_ge (d n) t with h|h
  · let v := min (t:ℝ) (d (n+1):ℝ)
    have hu : (d n:ℝ) ≤ v := le_min h.le hs.le
    have he (i) : (∫ z, f i v z ∂B.law i.2) = 0 := by
      have he := (hm i).setIntegral_eq hu
        (@MeasurableSet.univ _ (history Prod.fst (d n:ℝ)))
      rw [setIntegral_univ,setIntegral_univ] at he
      exact he.symm.trans (integral_eq_zero_of_ae (hz i))
    rw [p.portion_on h]
    obtain ⟨hi,hf⟩ := p.emit_cond hn hr (f:=fun i ↦ f i v)
      (fun i ↦ ((hm i).1 v).measurable.mono ((history Prod.fst).le v) le_rfl)
      (fun i ↦ (hm i).integrable v)
    rw [← setIntegral_condExp (Branch.past_le p n) hi hA]
    refine integral_eq_zero_of_ae (ae_restrict_of_ae ?_)
    filter_upwards [hf] with ω hω
    exact hω.trans (he _)
  · rw [p.portion_off h];simp

/-- Any row martingale starting at zero is a martingale after being
selected, shifted into the actual tape, and disclosed progressively. -/
theorem portion_mart (hn : n < p.schedule.steps) (hr : p.family n = B.rows hκ)
    (hs : ∀ i j, i < j → j ≤ p.schedule.steps → d i < d j)
    (hm : ∀ i, Martingale (f i) (history Prod.fst) (B.law i.2))
    (hz : ∀ i, ∀ᵐ ω ∂B.law i.2, f i (d n) ω = 0) :
    Martingale (p.portion d n f) (p.delayed d) p.full := by
  have hf : ∀ i t, Measurable (f i t) := fun i t ↦
    ((hm i).1 t).measurable.mono ((history Prod.fst).le t) le_rfl
  have hi := fun i t ↦ (hm i).integrable t
  have h₀ := hs n (n+1) n.lt_succ_self hn
  refine Arrows.martingale_set (p.portion_visible hn (fun i t ↦ ((hm i).1 t).measurable))
    (p.portion_int hn hr hf hi) ?_
  intro s t hst A hA
  rcases lt_or_ge (d n) s with h|h
  · rcases lt_or_ge s (d (n+1)) with hu|hu
    · rw [p.portion_on h,p.portion_on (h.trans_le hst),min_eq_left
        (show (s:ℝ) ≤ (d (n+1):ℝ) from hu.le)]
      refine p.emit_balance hn hr (fun i ↦ hf i _) (fun i ↦ hf i _)
        (fun i ↦ hi i _) (fun i ↦ hi i _) ?_ ((p.not_ahead hs hn hu) A hA)
      exact fun i _ hD ↦ (hm i).setIntegral_eq (le_min hst hu.le) hD
    · rw [p.portion_fixed h₀ hu hst]
  · have hp : MeasurableSet[p.past n] A := by
      rw [← p.exact_grid hs hn.le]
      exact (p.delayed d).mono h _ hA
    rw [p.portion_initial hn hr h₀ hm hz hp, p.portion_initial hn hr h₀ hm hz hp]

end LSV.Glue.Policy
