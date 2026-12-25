module

public import LSV.GridNormalized

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
namespace LSV.BernsteinGrid.Block
open Arrows
variable {ι : Type*} [Fintype ι] {N : ℕ} (B : Block ι N)

theorem weighted_projection (i : ι) (k₀ : Node N) (ω : Cloud N) {t : ℝ} (ht : t ≤ B.b)
    {G : Arrow N → ℝ} (hm : Measurable G) {c : ℝ} (hb : ∀ e, |G e| ≤ c)
    (f : ℝ → ℝ) (he : ∀ e, G e = f (B.variance i k₀ ω e.1) * (spot k₀ e ω)^2) :
    (∫ e, if e.1 ≤ t then G e else 0 ∂(B.marks i).clock) =
      ∫ u in Ioc B.s t, f (B.variance i k₀ ω u) * (B.variance i k₀ ω u) := by
  refine ((B.marks i).integral_until hm hb ht).trans (integral_congr_ae (ae_of_all _ fun u ↦ ?_))
  change (B.marks i).push G u = f _ * (B.quad _ i u)
  rw [← B.push_bracket]
  unfold Marks.push
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [he]
  change _ * (f (B.variance i k₀ ω u) * spot k₀ (u,m) ω ^ 2) =
    f (B.variance i k₀ ω u) * (_ * spot k₀ (u,m) ω ^ 2)
  ring

theorem projection_squared (i : ι) (k₀ : Node N) (ω : Cloud N) {t : ℝ} (ht : t ≤ B.b)
    {κ : ℝ} (hκ : 0 < κ) :
    compensator Prod.fst (B.marks i).clock (fun e v ↦ B.normalized i k₀ κ e v ^ 2) t ω =
      ∫ u in Ioc B.s t, 1 - gap κ (B.variance i k₀ ω u) := by
  have hm := measurable_second_arg (g:=B.normalized i k₀ κ) (B.good_norm i k₀ hκ).meas ω
  refine (B.weighted_projection i k₀ ω ht (hm.pow_const (2:ℕ))
    (c:=((Real.sqrt κ)⁻¹ * (N:ℝ)⁻¹)^2)
    (fun e ↦ by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (B.norm_bound _ _ hκ _ _) _)
    (fun a ↦ (invRoot κ a)^2) (fun e ↦ mul_pow _ _ _)).trans ?_
  exact integral_congr_ae (ae_of_all _ fun u ↦ (invRoot_scale hκ _).1)

theorem projection_cross (i : ι) (k₀ : Node N) (ω : Cloud N) {t : ℝ} (ht : t ≤ B.b)
    {κ : ℝ} (hκ : 0 < κ) :
    compensator Prod.fst (B.marks i).clock (fun e v ↦ spot k₀ e v * B.normalized i k₀ κ e v) t ω =
      ∫ u in Ioc B.s t, activeRoot κ (B.variance i k₀ ω u) := by
  have hm := measurable_second_arg (g:=B.normalized i k₀ κ) (B.good_norm i k₀ hκ).meas ω
  refine (B.weighted_projection i k₀ ω ht
    (G:=fun e ↦ spot k₀ e ω * B.normalized i k₀ κ e ω) ((spot_slice k₀ ω).mul hm)
    (c:=(N:ℝ)⁻¹ * ((Real.sqrt κ)⁻¹ * (N:ℝ)⁻¹))
    (fun e ↦ by
      rw [abs_mul]
      exact mul_le_mul (spot_bound _ _ _) (B.norm_bound _ _ hκ _ _) (abs_nonneg _) (by positivity))
    (invRoot κ) (fun e ↦ by unfold normalized; ring)).trans ?_
  exact integral_congr_ae (ae_of_all _ fun u ↦ (invRoot_scale hκ _).2)

end LSV.BernsteinGrid.Block
