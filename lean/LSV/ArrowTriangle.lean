module

public import LSV.ArrowMartingale

@[expose] public section

/-! # Deterministic integration by parts for discrete and continuous clocks.
No stochastic integration theorem is assumed: triangular products are split
according to their two time arguments, with a diagonal term for the jumps. -/
noncomputable section
open MeasureTheory Set Filter
namespace LSV.Arrows
variable {E : Type} {τ : E → ℝ} {g : E → ℝ}

def tri (τ : E → ℝ) (g : E → ℝ) (e a : E) := if τ a < τ e then g e * g a else 0

theorem tri_swap {e a : E} (hne : τ a ≠ τ e) :
    tri τ g e a + tri τ g a e = g e * g a := by
  rcases lt_or_gt_of_ne hne with h|h
  · simp [tri,h,h.not_gt]
  · simp [tri,h,h.not_gt,mul_comm]

theorem tri_before (ω : Sample E) (e : E) :
    total ω (tri τ g e) = g e * before τ ω (τ e) g := by
  unfold total before
  simp [total,tri,Finset.mul_sum]

theorem total_square {ω : Sample E} (h : DistinctTimes τ ω) (g : E → ℝ) :
    (total ω g)^2 = total ω (fun e ↦ (g e)^2) +
      2 * total ω (fun e ↦ total ω (tri τ g e)) := by
  have e := sum_telescope h (0:ℝ) g (fun z ↦ z^2) Finset.univ
    (by intros; exact Finset.mem_univ _)
  simp only [zero_add,show (0 : ℝ)^2 = 0 by norm_num] at e
  rw [show total ω g = ∑ i : Fin ω.1, g (ω.2 i.val) by rfl,e]
  simp_rw [tri_before]
  unfold total
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [MeasurableSpace E] {Λ : Measure E} [IsFiniteMeasure Λ]

omit [IsFiniteMeasure Λ] in
theorem tri_second (hτ : Measurable τ) (hg : Integrable g Λ) (e : E) :
    Integrable (tri τ g e) Λ := by
  exact (hg.const_mul (g e)).indicator (measurableSet_lt hτ (measurable_const (a:=τ e)))

omit [IsFiniteMeasure Λ] in
theorem tri_first (hτ : Measurable τ) (hg : Integrable g Λ) (a : E) :
    Integrable (fun e ↦ tri τ g e a) Λ :=
  (hg.mul_const (g a)).indicator (measurableSet_lt (measurable_const (a:=τ a)) hτ)

omit [IsFiniteMeasure Λ] in
theorem tri_joint (hτ : Measurable τ) (hg : Integrable g Λ) :
    Integrable (Function.uncurry (tri τ g)) (Λ.prod Λ) :=
  (hg.mul_prod hg).indicator (measurableSet_lt (hτ.comp measurable_snd) (hτ.comp measurable_fst))

omit [IsFiniteMeasure Λ] in
theorem tri_mix (hτ : Measurable τ) (hd : ∀ t, ∀ᵐ e ∂Λ, τ e ≠ t)
    (hg : Integrable g Λ) (a : E) :
    (∫ e, tri τ g a e ∂Λ) + (∫ e, tri τ g e a ∂Λ) = g a * (∫ e, g e ∂Λ) := by
  rw [← integral_add (tri_second hτ hg _) (tri_first hτ hg _),← integral_const_mul]
  exact integral_congr_ae ((hd (τ a)).mono (fun e he ↦ tri_swap he))

theorem integral_square (hτ : Measurable τ) (hd : ∀ t, ∀ᵐ e ∂Λ, τ e ≠ t)
    (hg : Integrable g Λ) :
    (∫ e, g e ∂Λ)^2 = 2 * ∫ e, ∫ a, tri τ g e a ∂Λ ∂Λ := by
  have hi := tri_joint hτ hg
  have h1 : Integrable (fun e ↦ ∫ a, tri τ g e a ∂Λ) Λ := hi.integral_prod_left
  have h2 : Integrable (fun e ↦ ∫ a, tri τ g a e ∂Λ) Λ := hi.integral_prod_right
  rw [two_mul]
  conv_rhs => rhs; rw [integral_integral_swap hi]
  rw [← integral_add h1 h2]
  simp_rw [tri_mix hτ hd hg]
  rw [integral_mul_const,pow_two]

omit [IsFiniteMeasure Λ] in
theorem integral_total (hτ : Measurable τ) (hd : ∀ t, ∀ᵐ e ∂Λ, τ e ≠ t)
    (hg : Integrable g Λ) (ω : Sample E) :
    total ω g * (∫ e, g e ∂Λ) =
      total ω (fun a ↦ ∫ e, tri τ g a e ∂Λ) + ∫ e, total ω (tri τ g e) ∂Λ := by
  unfold total
  rw [Finset.sum_mul, integral_finsetSum Finset.univ
    (f:=fun (i : Fin ω.1) e ↦ tri τ g e (ω.2 i.val)) (fun _ _ ↦ tri_first hτ hg _),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ ↦ (tri_mix hτ hd hg _).symm)

end LSV.Arrows
