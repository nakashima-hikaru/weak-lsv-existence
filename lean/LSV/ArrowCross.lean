module

public import LSV.ArrowBracket

@[expose] public section

/-! # Polarization on the common clock space. -/
noncomputable section
open MeasureTheory Filter Set
namespace LSV.Arrows
variable {E : Type} [MeasurableSpace E] [Nonempty E] {τ : E → ℝ}
variable {Λ : Measure E} [IsFiniteMeasure Λ] {G H : E → Sample E → ℝ}

omit [IsFiniteMeasure Λ] in
theorem Good.paid_sub (hG : Good τ Λ G) (hH : Good τ Λ H)
    (hτ : Measurable τ) (t : ℝ) (ω : Sample E) :
    paid τ Λ (fun e ω ↦ G e ω - H e ω) t ω =
      paid τ Λ G t ω - paid τ Λ H t ω := by
  have he : cut τ t (fun e ω ↦ G e ω - H e ω) =
      fun e ω ↦ cut τ t G e ω - cut τ t H e ω := by
    funext e ω
    by_cases h : τ e ≤ t <;> simp [cut,h]
  unfold paid comp total
  rw [he]
  dsimp only
  rw [Finset.sum_sub_distrib,integral_sub ((hG.stop hτ t).path ω) ((hH.stop hτ t).path ω)]
  ring

theorem Good.polar (hG : Good τ Λ G) (hH : Good τ Λ H)
    (hτ : Measurable τ) {c d : ℝ}
    (hg : ∀ e ω, |G e ω| ≤ c) (hh : ∀ e ω, |H e ω| ≤ d)
    (t : ℝ) (ω : Sample E) :
    compensator τ Λ (fun e ω ↦ G e ω * H e ω) t ω =
    (2:ℝ)⁻¹ * (compensator τ Λ (fun e ω ↦ G e ω ^ 2) t ω +
      compensator τ Λ (fun e ω ↦ H e ω ^ 2) t ω -
      compensator τ Λ (fun e ω ↦ (G e ω - H e ω)^2) t ω) := by
  have hi := ((hG.squared hg).stop hτ t).path ω
  have hj := ((hH.squared hh).stop hτ t).path ω
  have hk := (((hG.sub hH).squared (c:=c+d)
    (by intro e v; exact (abs_sub _ _).trans (add_le_add (hg _ _) (hh _ _)))).stop hτ t).path ω
  unfold compensator
  rw [← integral_add hi hj, ← integral_sub (show Integrable (fun e ↦ cut τ t (fun e v ↦ G e v ^ 2) e ω + cut τ t (fun e v ↦ H e v ^ 2) e ω) Λ from hi.add hj) hk, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun e ↦ ?_
  by_cases h : τ e ≤ t <;> simp [cut,h]
  ring

theorem Good.martingale_cross (hG : Good τ Λ G) (hH : Good τ Λ H)
    (hτ : Measurable τ) (hd : ∀ t, ∀ᵐ e ∂Λ, τ e ≠ t)
    {c d : ℝ} (hg : ∀ e ω, |G e ω| ≤ c) (hh : ∀ e ω, |H e ω| ≤ d) :
    Martingale (fun t ω ↦ paid τ Λ G t ω * paid τ Λ H t ω -
      compensator τ Λ (fun e v ↦ G e v * H e v) t ω) (history τ) (sample Λ) := by
  have hi := hG.martingale_squared hτ hd hg
  have hj := hH.martingale_squared hτ hd hh
  have hk := (hG.sub hH).martingale_squared hτ hd (c:=c+d)
    (by intro e v; exact (abs_sub _ _).trans (add_le_add (hg _ _) (hh _ _)))
  have ht := ((hi.add hj).sub hk).smul (2:ℝ)⁻¹
  convert ht using 1
  funext t ω
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  rw [hG.paid_sub hH hτ,hG.polar hH hτ hg hh]
  ring

end LSV.Arrows
