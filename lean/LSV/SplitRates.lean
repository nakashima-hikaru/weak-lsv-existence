module

public import LSV.Split

@[expose] public section

/-!
# §5. Equations (ratesda) and (rates) at one node

All rates still use the original (non-modified) conditional mean.
-/

noncomputable section
open Set
namespace LSV.Split
variable {ι : Type*} [Fintype ι]

def mean (q : ℝ) (v n : ι → ℝ) := weight v n / q
def refSpeed (h H q : ℝ) := h*H/q
def drift (h H q : ℝ) (v n : ι → ℝ) (i : ι) := refSpeed h H q * v i / mean q v n
def bracket (u h d : ℝ) := (1-u+h)*d
def up (u h d : ℝ) := (1-u)*d/(2*h^2)
def down (u h d : ℝ) := (1-u+2*h)*d/(2*h^2)

variable {v n : ι → ℝ} {u h H q d : ℝ}

lemma mean_bounds {w W : ℝ} (hq : 0 < q) (hn : 0 ≤ n) (hs : ∑ j, n j = q)
    (hv : ∀ i, v i ∈ Icc w W) : mean q v n ∈ Icc w W := by
  rw [mean,mem_Icc,le_div_iff₀ hq,div_le_iff₀ hq,← hs,Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hv i).1 (hn i),
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hv i).2 (hn i)⟩

lemma mean_pos (hq : 0 < q) (hw : 0 < weight v n) : 0 < mean q v n := div_pos hw hq

lemma mean_weight (hq : 0 < q) (v n : ι → ℝ) :
    q * mean q v n = ∑ i, v i * n i := by rw [mean,mul_div_cancel₀ _ hq.ne']; rfl

lemma ref_cancel (hq : 0 < q) (h H : ℝ) : q * refSpeed h H q = h*H := by
  rw [refSpeed,mul_div_cancel₀ _ hq.ne']

lemma drift_cancel (hq : 0 < q) (h H : ℝ) (v n : ι → ℝ) (i : ι) :
    drift h H q v n i = h * H * (v i / weight v n) := by
  rw [drift,refSpeed,mean]
  by_cases e : weight v n = 0
  · simp [e]
  field_simp

theorem speed_projection (hq : 0 < q) (hw : 0 < weight v n) (h H : ℝ) :
    ∑ i, n i * drift h H q v n i = h*H := by
  have he : ∀ i, n i * drift h H q v n i =
      h * H * (weight v n)⁻¹ * (v i * n i) := by
    intro i
    rw [drift_cancel hq, div_eq_mul_inv]; ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  change h * H * (weight v n)⁻¹ * weight v n = _
  rw [mul_assoc, inv_mul_cancel₀ hw.ne', mul_one]

lemma drift_nonneg (hh : 0 ≤ h) (hH : 0 ≤ H) (hq : 0 < q)
    (hw : 0 < weight v n) {i : ι} (hi : 0 ≤ v i) : 0 ≤ drift h H q v n i := by
  rw [drift_cancel hq]
  exact mul_nonneg (mul_nonneg hh hH) (div_nonneg hi hw.le)

lemma drift_le {w W α : ℝ} (hh : 0 ≤ h) (hH : 0 ≤ H) (ha : 0 < α) (hq : α ≤ q)
    (hm : w ≤ mean q v n) (hw : 0 < w) {i : ι} (hi : v i ∈ Icc (0:ℝ) W) :
    drift h H q v n i ≤ (h / α * W / w) * H := by
  rw [drift, refSpeed]
  have hp := ha.trans_le hq
  have h1 := div_le_div_of_nonneg_left (mul_nonneg hh hH) ha hq
  have h2 := mul_le_mul h1 hi.2 hi.1 (div_nonneg (mul_nonneg hh hH) ha.le)
  refine (div_le_div_of_nonneg_right h2 (hw.le.trans hm)).trans ?_
  refine (div_le_div_of_nonneg_left
    (mul_nonneg (div_nonneg (mul_nonneg hh hH) ha.le) (hi.1.trans hi.2)) hw hm).trans ?_
  exact le_of_eq (by ring)

lemma bracket_range (hu : u ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1)
    (hd : 0 ≤ d) : bracket u h d ∈ Icc (0:ℝ) (2*d) :=
  ⟨mul_nonneg (add_nonneg (sub_nonneg.mpr hu.2) hh.1) hd,
   mul_le_mul_of_nonneg_right (by linarith [hu.1,hh.2]) hd⟩

lemma jump_pos (hu : u ≤ 1) (hh : 0 < h) (hd : 0 ≤ d) :
    0 ≤ up u h d ∧ 0 ≤ down u h d := by
  have h' := sub_nonneg.mpr hu
  unfold up down
  constructor <;> positivity

lemma jump_bound (hu : u ∈ Icc (0:ℝ) 1) (hh : 0 < h) (hh' : h ≤ 1)
    (hd : 0 ≤ d) : up u h d + down u h d ≤ (2/h^2)*d := by
  rw [up,down,← add_div,div_mul_eq_mul_div]
  have hn := pow_pos hh 2
  apply (div_le_div_iff₀ (by positivity) hn).mpr
  have h := mul_le_mul_of_nonneg_right
    (show (1-u) + (1-u+2*h) ≤ 4 by linarith [hu.1]) (mul_nonneg hd hn.le)
  linarith only [h]

lemma jump_drift (u d : ℝ) (hh : 0 < h) : h * (up u h d - down u h d) = -d := by
  unfold up down
  field_simp; ring

lemma jump_bracket (u d : ℝ) (hh : 0 < h) :
    h^2 * (up u h d + down u h d) = bracket u h d := by
  unfold up down bracket
  field_simp; ring

lemma jump_up_flux (hq : 0 < q) (hh : 0 < h) (u H : ℝ) (v n : ι → ℝ) (i : ι) :
    n i * up u h (drift h H q v n i) =
      h⁻¹ * (1/2 * (1-u) * H) * fraction v n i := by
  rw [up,drift_cancel hq,fraction]
  by_cases e : weight v n = 0
  · simp [e]
  field_simp

lemma jump_down_flux (hq : 0 < q) (hh : 0 < h) (u H : ℝ) (v n : ι → ℝ) (i : ι) :
    n i * down u h (drift h H q v n i) =
      (h⁻¹ * (1/2 * (1-u) * H) + H) * fraction v n i := by
  rw [down,drift_cancel hq,fraction]
  by_cases e : weight v n = 0
  · simp [e]
  field_simp

end LSV.Split
