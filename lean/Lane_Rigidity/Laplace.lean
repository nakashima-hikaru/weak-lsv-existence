/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
The auxiliary rigidity argument: positivity of Γ on bounded measurable squares implies
positivity of 2Γ/(y+z) away from zero. Γ is represented as S−L; this
is valid for singular as well as absolutely continuous measures.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open MeasureTheory Filter Set

namespace LSV.Rigidity

variable {α : Type*} [MeasurableSpace α]

def weightedTest (v f : α → ℝ) (t : ℝ) (p : α × α) : ℝ :=
  f p.1 * f p.2 * Real.exp (-(v p.1 + v p.2) * t)

theorem laplace_integrable (ν : Measure (α × α)) [IsFiniteMeasure ν]
    {v f : α → ℝ} (hv : Measurable v) (hf : Measurable f)
    {B l : ℝ} (hl : 0 < l) (hb : ∀ x, |f x| ≤ B)
    (hs : ∀ x, f x ≠ 0 → l ≤ v x) :
    Integrable (Function.uncurry (weightedTest v f))
      ((volume.restrict (Ioi (0 : ℝ))).prod ν) := by
  have hi : Integrable (fun t : ℝ => Real.exp ((-(l+l)) * t))
      (volume.restrict (Ioi (0 : ℝ))) := integrableOn_exp_mul_Ioi (by linarith) _
  have hd := hi.mul_prod (integrable_const (μ := ν) (B * B))
  apply hd.mono'
  · unfold Function.uncurry weightedTest
    fun_prop
  have ht : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), 0 < t :=
    ae_restrict_mem measurableSet_Ioi
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht] with p hp
  rcases p with ⟨t,x,y⟩
  change 0 < t at hp
  change ‖f x * f y * _‖ ≤ Real.exp (_ * t) * (B * B)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  have hB := (abs_nonneg (f x)).trans (hb x)
  by_cases hx : f x = 0
  · rw [hx, abs_zero, zero_mul, mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)
  by_cases hy : f y = 0
  · rw [hy, abs_zero, mul_zero, mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)
  have hk := add_le_add (hs x hx) (hs y hy)
  exact mul_le_mul
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hk) hp.le))
    (mul_le_mul (hb x) (hb y) (abs_nonneg _) hB)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le

theorem laplace_identity (ν : Measure (α × α)) [IsFiniteMeasure ν]
    {v f : α → ℝ} (hp : ∀ x, 0 < v x)
    (hi : Integrable (Function.uncurry (weightedTest v f))
      ((volume.restrict (Ioi (0 : ℝ))).prod ν)) :
    (∫ t in Ioi (0 : ℝ), ∫ p, weightedTest v f t p ∂ν) =
    (∫ p, f p.1 * f p.2 / (v p.1 + v p.2) ∂ν) := by
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    have hs : -(v p.1 + v p.2) < 0 := neg_neg_of_pos (add_pos (hp p.1) (hp p.2))
    dsimp only [weightedTest]
    rw [integral_const_mul, integral_exp_mul_Ioi hs, mul_zero, Real.exp_zero,
      neg_div_neg_eq, ← mul_div_assoc, mul_one]

/-- The compact-test inequality for J₀−J, with the common 2 suppressed. -/
theorem laplace_preserves_positivity (S L : Measure (α × α))
    [IsFiniteMeasure S] [IsFiniteMeasure L]
    (hq : ∀ φ : α → ℝ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) →
      (∫ p, φ p.1 * φ p.2 ∂L) ≤ (∫ p, φ p.1 * φ p.2 ∂S))
    {v f : α → ℝ} (hp : ∀ x, 0 < v x)
    (hv : Measurable v) (hf : Measurable f)
    {B l : ℝ} (hl : 0 < l) (hb : ∀ x, |f x| ≤ B)
    (hs : ∀ x, f x ≠ 0 → l ≤ v x) :
    (∫ p, f p.1 * f p.2 / (v p.1 + v p.2) ∂L)
    ≤ (∫ p, f p.1 * f p.2 / (v p.1 + v p.2) ∂S) := by
  have hS := laplace_integrable S hv hf hl hb hs
  have hL := laplace_integrable L hv hf hl hb hs
  rw [← laplace_identity L hp hL, ← laplace_identity S hp hS]
  apply integral_mono_ae hL.integral_prod_left hS.integral_prod_left
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  change 0 < t at ht
  let φ := fun x => f x * Real.exp (-v x * t)
  have hφ : Measurable φ := by unfold φ; fun_prop
  have hφb (x : α) : |φ x| ≤ B := by
    unfold φ
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (-v x * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hp x).le) ht.le)
    exact (mul_le_of_le_one_right (abs_nonneg _) he).trans (hb x)
  have he (p : α × α) : weightedTest v f t p = φ p.1 * φ p.2 := by
    unfold weightedTest φ
    rw [neg_add, add_mul, Real.exp_add]
    ring
  change (∫ p, weightedTest v f t p ∂L) ≤ ∫ p, weightedTest v f t p ∂S
  simp_rw [he]
  exact hq φ hφ ⟨B,hφb⟩

end LSV.Rigidity
