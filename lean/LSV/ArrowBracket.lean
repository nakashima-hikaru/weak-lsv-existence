module

public import LSV.ArrowSecond

@[expose] public section

/-! # Quadratic compensation of the genuine Poisson martingale. -/
noncomputable section
open MeasureTheory Set Filter
namespace LSV.Arrows
variable {E : Type} [MeasurableSpace E] {τ : E → ℝ}
variable {Λ : Measure E} [IsFiniteMeasure Λ] {G : E → Sample E → ℝ}

theorem second_identity (hτ : Measurable τ) (hd : ∀ t, ∀ᵐ e ∂Λ, τ e ≠ t)
    {ω : Sample E} (h : DistinctTimes τ ω) (hG : Integrable (fun e ↦ G e ω) Λ)
    (hSq : Integrable (fun e ↦ G e ω ^ 2) Λ) :
    comp Λ (second τ Λ G) ω = (comp Λ G ω)^2 - ∫ e, G e ω ^ 2 ∂Λ := by
  let g := fun e ↦ G e ω
  let U (e : E) := total ω (tri τ g e)
  let V (e : E) := ∫ a, tri τ g e a ∂Λ
  have hu : Integrable U Λ := integrable_finsetSum Finset.univ
      (f:=fun (i : Fin ω.1) e ↦ tri τ g e (ω.2 i.val)) (fun _ _ ↦ tri_first hτ hG _)
  have hv : Integrable V Λ := (tri_joint hτ hG).integral_prod_left
  have hsum : total ω (fun e ↦ second τ Λ G e ω) =
      total ω (fun e ↦ g e^2) + 2 * (total ω U - total ω V) := by
    unfold total second
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hei : ∫ e, second τ Λ G e ω ∂Λ = (∫ e, g e ^ 2 ∂Λ) +
      2 * ((∫ e, U e ∂Λ) - ∫ e, V e ∂Λ) := by
    change (∫ e, G e ω ^ 2 + 2 * (U e - V e) ∂Λ) = _
    rw [integral_add hSq ((show Integrable (fun e ↦ U e - V e) Λ from hu.sub hv).const_mul 2),
      integral_const_mul,integral_sub hu hv]
  have ht : (total ω g)^2 = total ω (fun e ↦ g e^2) + 2 * total ω U := total_square h g
  have hc : total ω g * (∫ e,g e ∂Λ) = total ω V + ∫ e, U e ∂Λ :=
    integral_total hτ hd hG ω
  have hi : (∫ e,g e ∂Λ)^2 = 2 * ∫ e, V e ∂Λ := integral_square hτ hd hG
  change total ω (fun e ↦ second τ Λ G e ω) - (∫ e, second τ Λ G e ω ∂Λ) =
    (total ω g - (∫ e, g e ∂Λ))^2 - ∫ e, g e^2 ∂Λ
  rw [hsum, hei]
  linarith only [ht,hc,hi]

def compensator (τ : E → ℝ) (Λ : Measure E) (G : E → Sample E → ℝ)
    (t : ℝ) (ω : Sample E) := ∫ e, cut τ t G e ω ∂Λ

variable [Nonempty E]

theorem Good.visible_compensator (h : Good τ Λ G) (hτ : Measurable τ) (t : ℝ) :
    Measurable[history τ t] (compensator τ Λ G t) := by
  have hm : Measurable (Function.uncurry (fun ω e ↦ cut τ t G e ω)) :=
    (h.stop hτ t).meas.comp measurable_swap
  refine visible hm.stronglyMeasurable.integral_prod_right.measurable ?_
  intro ω η ha
  apply integral_congr_ae
  refine ae_of_all _ fun e ↦ ?_
  dsimp only [cut]
  split
  · rename_i he
    exact h.causal _ _ _ (ha.mono fun _ h' ↦ (le_of_lt h').trans he)
  · rfl

theorem Good.squared (h : Good τ Λ G) {c : ℝ} (hb : ∀ e ω, |G e ω| ≤ c) :
    Good τ Λ (fun e ω ↦ G e ω ^ 2) := by
  apply of_bounded Λ (G := fun e ω ↦ G e ω ^ 2) (h.meas.pow_const (2:ℕ))
    (τ := τ) (C := c^2) (by intro e ω η he; dsimp only; rw [h.causal e ω η he])
  intro e ω
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb _ _) _

theorem Good.martingale_squared (h : Good τ Λ G) (hτ : Measurable τ)
    (hd : ∀ t, ∀ᵐ e ∂Λ, τ e ≠ t)
    {c : ℝ} (hb : ∀ e ω, |G e ω| ≤ c) :
    Martingale (fun t ω ↦ (paid τ Λ G t ω)^2 -
      compensator τ Λ (fun e v ↦ G e v ^ 2) t ω) (history τ) (sample Λ) := by
  have hq := h.squared hb
  refine ((second_good hτ Λ h.meas h.causal hb).martingale hτ).congr ?_ ?_
  · intro t
    exact (((h.visible_paid hτ t).pow_const (2:ℕ)).sub
      (hq.visible_compensator hτ t)).stronglyMeasurable
  intro t
  filter_upwards [distinct_times Λ hτ hd] with ω hω
  have e : (fun a ↦ cut τ t G a ω ^ 2) = (fun a ↦ cut τ t (fun a v ↦ G a v ^ 2) a ω) := by
    funext a; by_cases ha : τ a ≤ t <;> simp [cut,ha]
  unfold paid compensator
  rw [second_stop,second_identity hτ hd hω ((h.stop hτ t).path ω)
    (by rw [e]; exact (hq.stop hτ t).path ω),e]

end LSV.Arrows
