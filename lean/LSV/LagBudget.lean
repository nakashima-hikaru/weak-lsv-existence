/-
§6. Sharp contraction constants for previous-block averaging. The
last block is charged on the right but never read; the first output is zero.
-/
module

public import LSV.LagCells
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open MeasureTheory Filter Set LSV.Statement
open scoped ENNReal

namespace LSV.Lag
variable {δ T : ℝ} {n k : ℕ} {f : ℝ → ℝ}

theorem step_integrable (h : 0 ≤ δ) (n : ℕ) (f : ℝ → ℝ) :
    IntegrableOn (step δ n f) (span δ n) := (step_int h n f id).1

theorem budget {J : ℝ → ℝ} (h : 0 < δ) (h₀ : J 0 = 0)
    (hp : ∀ x, 0 ≤ J x)
    (hJ : IntegrableOn (fun x => J (f x)) (span δ n))
    (hj : ∀ k < n, δ * J ((∫ x in B δ k, f x)/δ) ≤ ∫ x in B δ k, J (f x)) :
    (∫ x in span δ n, J (step δ n f x)) ≤ ∫ x in span δ n, J (f x) := by
  rw [(step_int h.le n f J).2,
    (partition h.le (fun k hk => hJ.mono_set (subset h.le hk))).2]
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ (fun k => ∫ x in B δ k, J (f x))]
    rw [show meanBefore f δ 0 = 0 by simp [meanBefore],h₀,mul_zero,add_zero]
    refine le_trans ?_ (le_add_of_nonneg_right (integral_nonneg fun x => hp (f x)))
    apply Finset.sum_le_sum
    intro k hk
    rw [average_succ]
    exact hj k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))

theorem contract_one (h : 0 < δ) (hf : IntegrableOn f (span δ n)) :
    (∫ x in span δ n, ‖step δ n f x‖) ≤ ∫ x in span δ n, ‖f x‖ := by
  apply budget (J := fun u => ‖u‖) h norm_zero norm_nonneg hf.norm
  intro k _
  rw [norm_div,Real.norm_eq_abs δ,abs_of_pos h,mul_div_cancel₀ _ h.ne']
  exact norm_integral_le_integral_norm _

theorem square_mean (h : 0 < δ) (hf : IntegrableOn f (B δ k))
    (hg : IntegrableOn (fun x => f x ^ 2) (B δ k)) :
    δ * (((∫ x in B δ k, f x)/δ)^2) ≤ ∫ x in B δ k, f x ^ 2 := by
  let u := (∫ x in B δ k, f x)/δ
  have he : δ*u = ∫ x in B δ k, f x := mul_div_cancel₀ _ h.ne'
  have hu : IntegrableOn (fun _ : ℝ => u^2) (B δ k) :=
    integrableOn_const (by rw [B,Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have h₁ : (∫ x in B δ k, (2*u)*f x-u^2) ≤ ∫ x in B δ k, f x ^ 2 :=
    integral_mono ((hf.const_mul (2*u)).sub hu) hg fun x => by nlinarith [sq_nonneg (u-f x)]
  rw [integral_sub (hf.const_mul _) hu,integral_const_mul,setIntegral_const,length h.le,
    smul_eq_mul,← he] at h₁
  change δ * u^2 ≤ _
  exact le_trans (by ring_nf; exact le_rfl) h₁

theorem contract_two (h : 0 < δ) (hf : IntegrableOn f (span δ n))
    (hg : IntegrableOn (fun x => f x ^ 2) (span δ n)) :
    (∫ x in span δ n, step δ n f x ^ 2) ≤ ∫ x in span δ n, f x ^ 2 := by
  apply budget (J := fun u => u^2) h (by norm_num) sq_nonneg hg
  exact fun k hk => square_mean h (hf.mono_set (subset h.le hk))
    (hg.mono_set (subset h.le hk))

/-- Dyadic step approximation with no clipping or rounding. -/
def lag (T : ℝ) (f : ℝ → ℝ) (j : ℕ) := step (mesh T j) (2^j) f

theorem lag_integrable (hT : 0 < T) (f : ℝ → ℝ) (n : ℕ) :
    IntegrableOn (lag T f n) (Ioc 0 T) := by
  have hh := step_integrable (mesh_pos hT n).le (2^n) f
  rwa [domain] at hh

theorem lag_one (hT : 0 < T) {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 T))
    (hg : IntegrableOn g (Ioc 0 T)) (n : ℕ) :
    (∫ x in Ioc 0 T, ‖lag T f n x - lag T g n x‖) ≤ ∫ x in Ioc 0 T, ‖f x-g x‖ := by
  have h₁ : IntegrableOn f (span (mesh T n) (2^n)) := by rwa [domain]
  have h₂ : IntegrableOn g (span (mesh T n) (2^n)) := by rwa [domain]
  have hi := contract_one (mesh_pos hT n) (f := fun x => f x - g x) (h₁.sub h₂)
  rw [step_sub (mesh_pos hT n).le h₁ h₂,domain] at hi
  exact hi

theorem lag_two (hT : 0 < T) {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 T))
    (hg : IntegrableOn g (Ioc 0 T))
    (hs : IntegrableOn (fun x => (f x - g x)^2) (Ioc 0 T)) (n : ℕ) :
    (∫ x in Ioc 0 T, (lag T f n x - lag T g n x)^2) ≤ ∫ x in Ioc 0 T, (f x-g x)^2 := by
  have h₁ : IntegrableOn f (span (mesh T n) (2^n)) := by rwa [domain]
  have h₂ : IntegrableOn g (span (mesh T n) (2^n)) := by rwa [domain]
  have hi := contract_two (mesh_pos hT n) (f := fun x => f x - g x) (h₁.sub h₂) (by rwa [domain])
  rw [step_sub (mesh_pos hT n).le h₁ h₂,domain] at hi
  exact hi

end LSV.Lag
