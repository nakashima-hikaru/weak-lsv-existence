/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
The auxiliary rigidity argument: exact size-bias identities and the pointwise integrands of
(4.2) and (4.3). The level values are real numbers; positivity is explicit.
There is no finite-level assumption in this file.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace LSV.Rigidity

noncomputable section

/-- The compactifying coordinate on the positive levels. -/
def level (v : ℝ) : ℝ := v / (1 + v)

theorem level_mem {v : ℝ} (hv : 0 < v) : 0 < level v ∧ level v < 1 := by
  have hp : 0 < 1 + v := add_pos zero_lt_one hv
  exact ⟨div_pos hv hp, (div_lt_iff₀ hp).2 (by linarith)⟩

theorem level_inverse {v : ℝ} (hv : 0 < v) : level v / (1 - level v) = v := by
  have hp : 0 < 1 - level v := sub_pos.mpr (level_mem hv).2
  have h : 0 < 1 + v := add_pos zero_lt_one hv
  rw [div_eq_iff hp.ne']
  unfold level
  field_simp
  ring

/-- The identity tested in the compactification before taking a Young measure.
Here p and q are masses linked by the size bias on a row of mean m. -/
theorem level_bias {v m p q : ℝ} (hv : 0 < v) (hm : 0 < m)
    (h : v * p = m * q) :
    (1 - level m) * (level v * p) = level m * ((1 - level v) * q) := by
  have hv' : 0 < 1 + v := add_pos zero_lt_one hv
  have hm' : 0 < 1 + m := add_pos zero_lt_one hm
  unfold level
  field_simp
  linarith

/-- Testing the limiting compact identity with the constant 1 rules out both
endpoints without ever assuming the barycentric first moment is finite. -/
theorem theta_interior {θ r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    (h : (1 - θ) * r = θ * p) :
    0 < θ ∧ θ < 1 := by
  have hs : 0 < r + p := add_pos hr hp
  have ht : θ = r / (r + p) := (eq_div_iff hs.ne').2 (by linarith)
  rw [ht]
  exact ⟨div_pos hr hs, (div_lt_iff₀ hs).2 (by linarith)⟩

/-- Paper notation K_a, evaluated at two levels y,z with a(y)=u, a(z)=v. -/
def K (y z u v : ℝ) : ℝ := (y * u + z * v) / (y + z)

/-- Paper notation g_f with u=f(y), v=f(z). -/
def g (y z u v : ℝ) : ℝ := (z * u + y * v) / (y + z)

theorem K_swap (y z u v : ℝ) : K z y v u = K y z u v := by
  unfold K
  rw [add_comm (z * v), add_comm z y]

theorem g_swap (y z u v : ℝ) : g z y v u = g y z u v := by
  unfold g
  rw [add_comm (y * v), add_comm z y]

theorem K_mem {y z u v : ℝ} (hy : 0 < y) (hz : 0 < z)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    0 ≤ K y z u v ∧ K y z u v ≤ 1 := by
  have hs := add_pos hy hz
  refine ⟨div_nonneg (add_nonneg (mul_nonneg hy.le hu.1)
    (mul_nonneg hz.le hv.1)) hs.le, (div_le_iff₀ hs).2 ?_⟩
  simpa only [one_mul, mul_one] using
    add_le_add (mul_le_mul_of_nonneg_left hu.2 hy.le) (mul_le_mul_of_nonneg_left hv.2 hz.le)

theorem g_add_K {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (u v : ℝ) :
    g y z u v + K y z u v = u + v := by
  unfold g K
  rw [← add_div, div_eq_iff (add_pos hy hz).ne']
  ring

/-- Integrating both sides against the symmetric product P ⊗ P and
dividing by 2M gives (P ⊗ Q)(g_f) = P(f). -/
theorem paired_size_bias {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (u v : ℝ) :
    z * g y z u v + y * g z y v u = z * u + y * v := by
  rw [g_swap y z u v, ← add_mul, add_comm z y]
  unfold g
  exact mul_div_cancel₀ _ (add_pos hy hz).ne'

/-- (4.2), density with respect to τ ⊗ τ, where
dR/dτ = (1-a)/v and dΠ/dτ = a. -/
theorem eq_4_2 {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (u v : ℝ) :
    y * z * (((1-u) / y * v + u * ((1-v) / z)) / (y+z)) =
      K y z u v - u*v := by
  have hs := add_pos hy hz
  unfold K
  field_simp
  ring

/-- Oriented integrand preceding symmetrization in (4.3). -/
def oriented (y z u v : ℝ) : ℝ := (v-u)*(1-u)*v / (y+z)

theorem change_density {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (u v : ℝ) :
    (g y z u v - u) * ((1-u) / y) * v = oriented y z u v := by
  have hs := add_pos hy hz
  unfold g oriented
  field_simp
  ring

theorem eq_4_3 (y z u v : ℝ) :
    oriented y z u v + oriented z y v u = (u-v)^2 / (y+z) := by
  unfold oriented
  rw [add_comm z y, ← add_div]
  congr 1
  ring

theorem eq_4_3_nonneg {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (u v : ℝ) :
    0 ≤ oriented y z u v + oriented z y v u := by
  rw [eq_4_3 y z]
  exact div_nonneg (sq_nonneg _) (add_pos hy hz).le

theorem eq_4_3_eq_zero_iff {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (u v : ℝ) :
    oriented y z u v + oriented z y v u = 0 ↔ u = v := by
  rw [eq_4_3 y z, div_eq_zero_iff]
  simp [(add_pos hy hz).ne', sub_eq_zero]

/-- Strict moment defect in the last paragraph, for M>0 and m>0.
After integration, the right side vanishes when E M=m and E(1/M)=1/m. -/
theorem mean_defect {M : ℝ} (hM : 0 < M) (m : ℝ) :
    (M-m)^2 / M = M - 2*m + m^2 / M := by
  field_simp
  ring

end

end LSV.Rigidity
