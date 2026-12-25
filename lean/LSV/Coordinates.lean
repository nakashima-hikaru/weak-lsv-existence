/-
(2.1) and §8. Price and bounded coordinates; sign of the
diffusion (not just its square); pathwise inverse-clock bound.
-/
module

public import LSV.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

noncomputable section
open Set LSV.Product
namespace LSV.Coordinates

def phi (x : ℝ) := Real.exp x / (1+Real.exp x)
def spot (u : ℝ) := u/(1-u)
def invPhi (u : ℝ) := Real.log (spot u)

theorem interior (x : ℝ) : phi x ∈ Ioo 0 1 := by
  have he := Real.exp_pos x
  have hp : 0 < 1 + Real.exp x := by linarith
  exact ⟨div_pos he hp,(div_lt_iff₀ hp).mpr (by linarith)⟩

theorem phi_continuous : Continuous phi := Real.continuous_exp.div
  (continuous_const.add Real.continuous_exp) fun x => by positivity

theorem complement (x : ℝ) : 1 - phi x = 1/(1+Real.exp x) := by
  have hp : 0 < 1+Real.exp x := by positivity
  rw [phi]
  field_simp
  ring

theorem spot_phi (x : ℝ) : spot (phi x) = Real.exp x := by
  have hp : 0 < 1+Real.exp x := by positivity
  rw [spot,complement,phi]
  field_simp

theorem left_inv (x : ℝ) : invPhi (phi x) = x := by
  rw [invPhi,spot_phi,Real.log_exp]

theorem right_inv {u : ℝ} (h : u ∈ Ioo 0 1) : phi (invPhi u) = u := by
  obtain ⟨h₀,h₁⟩ := h
  have hs : 0 < 1-u := sub_pos.mpr h₁
  have hd := div_pos h₀ hs
  rw [phi,invPhi,spot,Real.exp_log hd,div_eq_iff (by positivity)]
  field_simp
  ring

theorem spot_numer {u : ℝ} (h : u ∈ Ioo 0 1) {N : ℝ} (hn : 0 < N) :
    N/(1+N) ≤ u ↔ N ≤ spot u := by
  have h' : 0 < 1-u := sub_pos.mpr h.2
  rw [spot,div_le_iff₀ (by positivity),le_div_iff₀ h']
  constructor <;> intro H <;> linarith

theorem spot_drift {u : ℝ} (h : u < 1) (D : ℝ) :
    -D / (1-u)^2 + (1-u)*D / (1-u)^3 = 0 := by
  have hs := sub_pos.mpr h
  field_simp
  ring

theorem diffusion {u c L : ℝ} (hu : u ∈ Ioo 0 1) (hc : 0 ≤ c) (hl : 0 ≤ L) :
    u*(1-u)*(c*Real.sqrt L) = Real.sqrt ((1-u)*(alphaInterior u c*L)) := by
  have h₁ := sub_pos.mpr hu.2
  have h₂ := hu.1
  rw [← transformed_variance]
  have he : (u*(1-u)*(c*Real.sqrt L))^2 = (u*(1-u))^2 * (c^2*L) := by
    rw [mul_pow,mul_pow c,Real.sq_sqrt hl]
  rw [← he,Real.sqrt_sq (by positivity)]

theorem sqrt_gap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b)^2 ≤ |a-b| := by
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [Real.sq_sqrt ha,Real.sq_sqrt hb,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg a)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [Real.sq_sqrt ha,Real.sq_sqrt hb,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg b)]

theorem sigma_gap {u v d e : ℝ} (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1)
    (hd : 0 ≤ d) (he : 0 ≤ e) :
    (Real.sqrt ((1-u)*d) - Real.sqrt ((1-v)*e))^2 ≤ |d-e| + e*|u-v| := by
  refine (sqrt_gap (mul_nonneg (sub_nonneg.mpr hu.2) hd)
    (mul_nonneg (sub_nonneg.mpr hv.2) he)).trans ?_
  rw [show (1-u)*d - (1-v)*e = (1-u)*(d-e)+e*(v-u) by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu.2),abs_of_nonneg he,abs_sub_comm v u]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hu.1])) le_rfl

theorem path_min {A : Type*} [TopologicalSpace A] {s : Set A} (hs : IsCompact s)
    (hn : s.Nonempty) {u : A → ℝ} (hc : ContinuousOn u s) (hi : ∀ t ∈ s, u t ∈ Ioo 0 1) :
    ∃ k : ℝ, 0 < k ∧ ∀ t ∈ s, k ≤ (u t)^2*(1-u t) := by
  obtain ⟨t,ht,hmin⟩ := hs.exists_isMinOn hn ((hc.pow 2).mul (continuousOn_const.sub hc))
  exact ⟨(u t)^2*(1-u t),mul_pos (sq_pos_of_pos (hi t ht).1) (sub_pos.mpr (hi t ht).2),
    fun _ h => hmin h⟩

theorem clock_gap {u k D : ℝ} (hk : 0 < k) (hu : k ≤ u^2*(1-u)) (hD : 0 ≤ D) :
    D / (u^2*(1-u)) ≤ k⁻¹ * D := by
  rw [mul_comm k⁻¹ D,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hD hk hu

end LSV.Coordinates
