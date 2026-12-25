module

public import LSV.NormalTaylor

@[expose] public section

/-!
# Lemma 6.1. The heat exponential and its one-step identity

The predictable multiplier is evaluated at the old spatial position
and the new deterministic time. The second-order term is centered by
the bracket increment; the time discretization remainder is quadratic.
-/

noncomputable section
open Filter Set Topology
namespace LSV.NormalStep

def heat (θ t x : ℝ) :=
  Complex.exp (linear θ * x - halfSq θ * (1 - t))

lemma continuous_heat (θ t : ℝ) : Continuous (heat θ t) := by
  unfold heat
  fun_prop

lemma heat_zero (θ : ℝ) : heat θ 0 0 = Complex.exp (-(θ:ℂ)^2 / 2) := by
  simp [heat, halfSq, neg_div]

lemma heat_one (θ x : ℝ) :
    heat θ 1 x = Complex.exp ((θ : ℂ) * x * Complex.I) := by
  simp only [heat, linear, Complex.ofReal_one, sub_self, mul_zero, sub_zero]
  congr 1
  ring

lemma heat_norm (θ x : ℝ) {t : ℝ} (ht : t ≤ 1) :
    ‖heat θ t x‖ ≤ 1 := by
  have he : heat θ t x =
      Complex.exp (linear θ * x) * Complex.exp (-halfSq θ * ((1-t : ℝ):ℂ)) := by
    unfold heat
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [he, norm_mul, unit_phase, one_mul]
  exact exp_halfSq θ (sub_nonneg.mpr ht)

def center (θ d h : ℝ) : ℂ := linear θ * d - halfSq θ * ((d^2 - h:ℝ) : ℂ)

lemma step_identity (θ x y a b h : ℝ) (hab : b - a = h) :
    heat θ b y - heat θ a x - heat θ b x * center θ (y-x) h =
      heat θ b x * (jumpErr θ (y-x) - timeErr θ h) := by
  have A : heat θ b y = heat θ b x * Complex.exp (linear θ * ((y-x:ℝ):ℂ)) := by
    unfold heat
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  have B : heat θ a x = heat θ b x * Complex.exp (-halfSq θ * h) := by
    subst h
    unfold heat
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  have eq (d : ℝ) : (linear θ * d)^2 / 2 = -halfSq θ * (d:ℂ)^2 := by
    unfold linear halfSq
    rw [mul_pow, mul_pow, Complex.I_sq]
    ring
  rw [A,B]
  unfold center jumpErr timeErr rem
  rw [eq]
  push_cast
  ring

lemma step_norm (θ x y a b h : ℝ) (hab : b - a = h) (hb : b ≤ 1) (hh : 0 ≤ h) :
    ‖heat θ b y - heat θ a x - heat θ b x * center θ (y-x) h‖ ≤
      ‖jumpErr θ (y-x)‖ + 3 * θ^4 * h^2 := by
  rw [step_identity θ x y a b h hab, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (heat_norm _ _ hb)).trans
    ((norm_sub_le _ _).trans (add_le_add le_rfl (time_sq _ hh)))

end LSV.NormalStep
