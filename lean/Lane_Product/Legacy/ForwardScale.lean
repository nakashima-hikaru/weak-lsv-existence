/- Forward-window auxiliary proof.
   Its use in the main proof is restricted to the upper bound for the narrowly continuous
   cumulative functions in §8, not to the full Radon assertion in §3. -/
/-
The forward-window argument: algebra on a smooth compactly supported test, estimation
on a forward parabolic window and closing the argument at points where the
common subsequence converges. The weak identities supplying the tested
inequality and the shifted-convolution estimate are separate obligations.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
open Filter
open scoped Topology

namespace LSV.ProductMeasure.Forward

/-- The right-hand side in (3.1), acting on φ via its jet (φ,φ_t,φ_y). -/
def action (S V b φ t y : ℝ) := -(S*V)*y + S^2*t/2 + S*b*φ

/-- Test the first primitive identity against Aφ. Here A'=n. -/
def balance (S V b A n φ t y : ℝ) := -S*(A*t) + V*(n*φ+A*y) - b*(A*φ)

/-- (3.2) before integration. The final two terms are total derivatives
of -z Aφ in space and A²φ/2 in time. The term z*S*y is -zν tested by φ. -/
theorem recenter (S V b A n z φ t y : ℝ) :
    action (S-A) (V-z) b φ t y =
      (action S V b φ t y + z*S*y - n*(V-z)*φ) +
      balance S V b A n φ t y - z*(n*φ+A*y) + A^2*t/2 := by
  unfold action balance
  ring

/-- Initial quadratic error alone bounds the signed forward difference. -/
theorem energy {h x y E : ℝ} (hp : 0 < h) (hy : 0 ≤ y)
    (hx : x ≤ (h*E)^2) : (x-y)/(2*h^2) ≤ E^2/2 := by
  rw [div_le_iff₀ (by positivity)]
  linarith [show (h*E)^2 = E^2/2 * (2*h^2) by ring]

/-- The two shifted spatial convolutions bound S on the middle window;
the same time drift estimate works with either sign. -/
theorem envelope {h n E L R S c A Δ : ℝ} (hp : 0 < h)
    (hL : L ≤ S) (hR : S ≤ R) (ha : |A-c| ≤ n*h)
    (hl : c-L ≤ 3*n*h+h*E+Δ) (hr : R-c ≤ 3*n*h+h*E+Δ) :
    |S-A|/h ≤ 4*n + E + Δ/h := by
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  obtain ⟨h₀,h₁⟩ := abs_le.mp ha
  apply abs_le.mpr
  constructor <;> linarith

/-- The volume of the enlarged parabolic box is 6h³. -/
theorem drift_scale {h : ℝ} (hp : 0 < h) (C V b : ℝ) :
    (C / h^2 * (6*h^3*V) + C/h * (6*h^3*b))/h = 6*C*(V+h*b) := by
  field_simp

/-- The total derivative and the source tested over the smaller box,
of volume 2h³. The radius h occurs with the source, not with V. -/
theorem error_scale {h : ℝ} (hp : 0 < h) (C R V b : ℝ) :
    (R*(C/h^2 * (2*h^3*V) + C/h * (2*h^3*b)))/h^2 = 2*C*(R/h)*(V+h*b) := by
  field_simp

theorem close {G N W a b e r : ℕ → ℝ} {g n z C : ℝ}
    (hg : Tendsto G atTop (𝓝 g)) (hn : Tendsto N atTop (𝓝 n))
    (hw : Tendsto W atTop (𝓝 z)) (ha : Tendsto a atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (hc : 0 ≤ C) (hp : ∀ᶠ j in atTop, 0 ≤ b j)
    (hr : ∀ᶠ j in atTop, r j ≤ 4*n+e j+6*C*a j)
    (ht : ∀ᶠ j in atTop, G j-z*N j-n*(W j-z) ≤ e j^2/2+2*C*r j*b j) :
    g ≤ n*z := by
  have h0 : Tendsto (fun j => G j-z*N j-n*(W j-z)) atTop (𝓝 (g-z*n)) := by
    simpa only [sub_self,mul_zero,sub_zero] using
      (hg.sub (hn.const_mul z)).sub ((hw.sub (tendsto_const_nhds (x := z))).const_mul n)
  have h1 : Tendsto (fun j => e j^2/2+2*C*(4*n+e j+6*C*a j)*b j) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_div,mul_zero,add_zero] using
      ((he.pow 2).div_const 2).add (((((tendsto_const_nhds (x := 4*n)).add he).add
        (ha.const_mul (6*C))).const_mul (2*C)).mul hb)
  have H : g-z*n ≤ 0 := by
    apply le_of_tendsto_of_tendsto h0 h1
    filter_upwards [ht,hr,hp] with j hj h₁ h₂
    exact hj.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂) _)
  linarith

end LSV.ProductMeasure.Forward
