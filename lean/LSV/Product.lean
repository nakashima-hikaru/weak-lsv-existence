/-
Sections 2 & 8. Coefficient and derivative values of the logistic identities
are real numbers. The differentiability/weak-limit steps are separate.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace LSV.Product

noncomputable section

/-- α from §2. On the complement of (0,1) the paper takes α=0;
this expression is only used after composing with the logistic map. -/
def alphaInterior (u c : ℝ) := u^2 * (1-u) * c^2

/-- Eq. (2.1): drift under the logistic change, using
φ' = u(1-u) and φ'' = u(1-u)(1-2u). -/
theorem transformed_drift (u c L : ℝ) :
    u*(1-u)*(-(c^2 * L)/2) + u*(1-u)*(1-2*u)*(c^2 * L)/2 =
      -(alphaInterior u c * L) := by
  unfold alphaInterior
  ring

theorem transformed_variance (u c L : ℝ) :
    (u*(1-u))^2 * (c^2 * L) = (1-u)*(alphaInterior u c*L) := by
  unfold alphaInterior
  ring

/-- Inverse logarithmic coordinate in §8: derivative and second derivative
are 1/(u(1-u)) and (2u-1)/(u(1-u))² respectively. -/
theorem inverse_drift {u : ℝ} (hu : 0 < u) (hu' : u < 1) (c L : ℝ) :
    -(alphaInterior u c*L)/(u*(1-u)) +
      (2*u-1)*((1-u)*(alphaInterior u c*L))/(2*(u*(1-u))^2) =
        -(c^2 * L)/2 := by
  have hp : 0 < 1-u := sub_pos.mpr hu'
  unfold alphaInterior
  field_simp
  ring

end
end LSV.Product
