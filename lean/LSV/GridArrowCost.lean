module

public import LSV.GridCloud

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
namespace LSV.BernsteinGrid.Block
open Arrows
variable {ι : Type*} [Fintype ι] {N : ℕ} (B : Block ι N)

theorem measurable_second_arg {Z E : Type} [MeasurableSpace Z] [MeasurableSpace E]
    {g : E → Z → ℝ} (h : Measurable (Function.uncurry g)) (v : Z) :
    Measurable (fun e ↦ g e v) := h.comp (measurable_id'.prodMk (measurable_const (a:=v)))

theorem spot_slice (k₀ : Node N) (ω : Cloud N) :
    Measurable (fun e ↦ spot k₀ e ω) := by
  exact measurable_second_arg (g := spot k₀) (obs_meas _ _) ω

theorem spot_projection (i : ι) (k₀ : Node N) (ω : Cloud N) {t : ℝ} (ht : t ≤ B.b) :
    compensator Prod.fst (B.marks i).clock (spot k₀) t ω =
      - ∫ u in Ioc B.s t, B.speed (preNode k₀ ω u) i u := by
  have hm : Measurable (fun e ↦ spot k₀ e ω) :=
    spot_slice k₀ ω
  refine ((B.marks i).integral_until hm (fun e ↦ spot_bound k₀ e ω) ht).trans ?_
  rw [← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun u ↦
    (B.push_eq i u (F:=fun e ↦ spot k₀ e ω) (H:=fun e ↦ delta e (preNode k₀ ω u))
      (fun _ ↦ rfl)).trans (B.push_drift i u _))

theorem bracket_projection (i : ι) (k₀ : Node N) (ω : Cloud N) {t : ℝ} (ht : t ≤ B.b) :
    compensator Prod.fst (B.marks i).clock (fun e v ↦ spot k₀ e v ^ 2) t ω =
      ∫ u in Ioc B.s t, B.quad (preNode k₀ ω u) i u := by
  have hm : Measurable (fun e ↦ spot k₀ e ω ^ 2) :=
    (spot_slice k₀ ω).pow_const 2
  refine ((B.marks i).integral_until hm (c:=((N:ℝ)⁻¹)^2)
    (fun e ↦ by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (spot_bound _ _ _) _) ht).trans ?_
  exact integral_congr_ae (ae_of_all _ fun u ↦
    (B.push_eq i u (F:=fun e ↦ spot k₀ e ω ^ 2) (H:=fun e ↦ (delta e (preNode k₀ ω u))^2)
      (fun _ ↦ rfl)).trans (B.push_bracket i u _))

end LSV.BernsteinGrid.Block
