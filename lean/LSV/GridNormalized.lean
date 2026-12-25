module

public import LSV.GridTransitions
public import LSV.GridArrowCost

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
namespace LSV.BernsteinGrid.Block
open Arrows
variable {ι : Type*} [Fintype ι] {N : ℕ} (B : Block ι N)

/-! # The stopped normalization of the chain martingale (§6).

This restriction is a cutoff on the *integrand*, not a lower bound
on the original variance. The missing clock will be filled independently. -/

def invRoot (κ a : ℝ) := if κ ≤ a then (Real.sqrt a)⁻¹ else 0

def activeRoot (κ a : ℝ) := if κ ≤ a then Real.sqrt a else 0

def gap (κ a : ℝ) := if κ ≤ a then (0:ℝ) else 1

theorem invRoot_meas (κ : ℝ) : Measurable (invRoot κ) :=
  Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_id.sqrt.inv measurable_const

theorem invRoot_le {κ : ℝ} (hκ : 0 < κ) (a : ℝ) : |invRoot κ a| ≤ (Real.sqrt κ)⁻¹ := by
  unfold invRoot
  split_ifs with h
  · rw [abs_of_nonneg (by positivity)]
    exact inv_anti₀ (Real.sqrt_pos.2 hκ) (Real.sqrt_le_sqrt h)
  · simp [Real.sqrt_nonneg]

theorem invRoot_scale {κ : ℝ} (hκ : 0 < κ) (a : ℝ) :
    invRoot κ a ^ 2 * a = 1 - gap κ a ∧ invRoot κ a * a = activeRoot κ a := by
  unfold invRoot gap activeRoot
  split_ifs with h
  · have ha : 0 < Real.sqrt a := Real.sqrt_pos.2 (hκ.trans_le h)
    have he := Real.sq_sqrt (hκ.trans_le h).le
    constructor
    · calc
        _ = (Real.sqrt a)⁻¹ ^ 2 * (Real.sqrt a)^2 := congrArg ((Real.sqrt a)⁻¹ ^ 2 * ·) he.symm
        _ = _ := by field_simp; ring
    · calc
        _ = (Real.sqrt a)⁻¹ * (Real.sqrt a)^2 := congrArg ((Real.sqrt a)⁻¹ * ·) he.symm
        _ = _ := by field_simp
  · norm_num

theorem quad_meas (i : ι) (k : Node N) : Measurable (B.quad k i) := by
  have he : B.quad k i = fun t ↦ ((N:ℝ)⁻¹)^2 * (B.plus k i t + B.minus k i t) :=
    funext fun t ↦ (B.characteristics k i t).2.1.symm
  rw [he]
  exact measurable_const.mul ((B.plus_meas k i).add (B.minus_meas k i))

def variance (i : ι) (k₀ : Node N) (ω : Cloud N) (u : ℝ) :=
  B.quad (preNode k₀ ω u) i u

theorem row_measurable {E K : Type} [MeasurableSpace E] [MeasurableSpace K] [Countable K]
    [MeasurableSingletonClass K] (f : K → ℝ → ℝ) (hf : ∀ k, Measurable (f k))
    {g : E → K} {u : E → ℝ} (hg : Measurable g) (hu : Measurable u) :
    Measurable (fun z ↦ f (g z) (u z)) := by
  have h : Measurable (fun x : ℝ × K ↦ f x.2 x.1) := measurable_from_prod_countable_left hf
  exact h.comp (hu.prodMk hg)

theorem variance_meas (i : ι) (k₀ : Node N) :
    Measurable (fun z : Cloud N × ℝ ↦ B.variance i k₀ z.1 z.2) :=
  row_measurable (fun k ↦ B.quad k i) (B.quad_meas i) (preNode_meas k₀) measurable_snd

def normalized (i : ι) (k₀ : Node N) (κ : ℝ) (e : Arrow N) (ω : Cloud N) :=
  invRoot κ (B.variance i k₀ ω e.1) * spot k₀ e ω

theorem norm_bound (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ)
    (e : Arrow N) (ω : Cloud N) :
    |B.normalized i k₀ κ e ω| ≤ (Real.sqrt κ)⁻¹ * (N:ℝ)⁻¹ := by
  rw [normalized,abs_mul]
  exact mul_le_mul (invRoot_le hκ _) (spot_bound _ _ _) (abs_nonneg _) (by positivity)

theorem good_norm (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) :
    Good Prod.fst (B.marks i).clock (B.normalized i k₀ κ) := by
  refine of_bounded _ ?_ ?_ (B.norm_bound i k₀ hκ)
  · have h : Measurable (fun z : Arrow N × Cloud N ↦ B.variance i k₀ z.2 z.1.1) :=
      row_measurable (fun k ↦ B.quad k i) (B.quad_meas i) 
        ((preNode_meas k₀).comp (measurable_snd.prodMk measurable_fst.fst)) measurable_fst.fst
    exact ((invRoot_meas κ).comp h).mul (B.good_spot i k₀).meas
  · intro e ω η he
    unfold normalized variance
    have hp : preNode k₀ ω e.1 = preNode k₀ η e.1 := preNode_causal k₀ e ω η he
    rw [hp,(B.good_spot i k₀).causal e ω η he]

end LSV.BernsteinGrid.Block
