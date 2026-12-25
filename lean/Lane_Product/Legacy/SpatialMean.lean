/- Forward-window auxiliary proof.
   Its use in the main proof is restricted to the upper bound for the narrowly continuous
   cumulative functions in §8, not to the full Radon assertion in §3. -/
/-
Lemma 3.1. Vertical monotonicity squeezes the entire inner strip
between the two shifted spatial means. No continuity in time is used.
-/
module

public import Lane_Product.Legacy.SpatialKernel

@[expose] public section

noncomputable section
open Set MeasureTheory Filter
namespace LSV.ProductMeasure.Forward

def sample (h u : ℝ) (f : ℝ → ℝ) := ∫ y, spatial h u y * f y

variable {h t u c v d ε : ℝ} {f : ℝ → ℝ} {S : Point → ℝ}

theorem sample_int (hh : 0 < h) (hm : Measurable f)
    (hc : ∀ y, |y-u| ≤ h → |f y| ≤ c) :
    Integrable (fun y => spatial h u y * f y) := by
  refine ((spatial_int hh u).mul_const c).mono'
    (((spatial_smooth h u).continuous.measurable.mul hm).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (spatial_pos hh u y)]
  by_cases he : |y-u| ≤ h
  · exact mul_le_mul_of_nonneg_left (hc y he) (spatial_pos hh u y)
  · simp [(spatial_small hh (lt_of_not_ge he).le).1]

theorem sample_le (hh : 0 < h)
    (hi : Integrable (fun y => spatial h u y * f y))
    (hb : ∀ y, |y-u| ≤ h → f y ≤ c) : sample h u f ≤ c := by
  have hw : (∫ y, spatial h u y * c) = c := by
    rw [integral_mul_const,spatial_mass hh,one_mul]
  apply le_trans (b := ∫ y, spatial h u y * c) _ hw.le
  apply integral_mono hi ((spatial_int hh u).mul_const c)
  intro y
  by_cases he : |y-u| ≤ h
  · exact mul_le_mul_of_nonneg_left (hb y he) (spatial_pos hh u y)
  · simp [(spatial_small hh (lt_of_not_ge he).le).1]

theorem le_sample (hh : 0 < h)
    (hi : Integrable (fun y => spatial h u y * f y))
    (hb : ∀ y, |y-u| ≤ h → c ≤ f y) : c ≤ sample h u f := by
  have hw : (∫ y, spatial h u y * c) = c := by
    rw [integral_mul_const,spatial_mass hh,one_mul]
  apply le_trans (b := ∫ y, spatial h u y * c) hw.ge
  apply integral_mono ((spatial_int hh u).mul_const c) hi
  intro y
  by_cases he : |y-u| ≤ h
  · exact mul_le_mul_of_nonneg_left (hb y he) (spatial_pos hh u y)
  · simp [(spatial_small hh (lt_of_not_ge he).le).1]

structure Cumulative (S : Point → ℝ) : Prop where
  measurable : Measurable S
  bounded : ∃ B, ∀ p, |S p| ≤ B
  monotone : ∀ s, Monotone (fun y => S (s,y))

def mean (S : Point → ℝ) (h u s : ℝ) := sample h u (fun y => S (s,y))
def tangentLine (S : Point → ℝ) (p : Point) (d y : ℝ) := S p + d*(y-p.2)
def Fit (S : Point → ℝ) (p : Point) (d h ε : ℝ) :=
  ∀ y : ℝ, |y-p.2| ≤ 3*h → |S (p.1,y) - tangentLine S p d y| ≤ h*ε

namespace Cumulative

theorem int (hs : Cumulative S) (hh : 0 < h) (u t : ℝ) :
    Integrable (fun y => spatial h u y * S (t,y)) := by
  obtain ⟨B,hB⟩ := hs.bounded
  exact sample_int (c := B) hh (hs.measurable.comp (measurable_const.prodMk measurable_id))
    (fun y _ => hB _)

theorem squeeze (hs : Cumulative S) (hh : 0 < h) (t : ℝ) {x : ℝ} (hx : |x-u| ≤ h) :
    mean S h (u-2*h) t ≤ S (t,x) ∧ S (t,x) ≤ mean S h (u+2*h) t := by
  rw [abs_le] at hx
  constructor
  · apply sample_le hh (hs.int hh _ t)
    intro y hy
    apply hs.monotone t
    linarith [(abs_le.mp hy).2]
  · apply le_sample hh (hs.int hh _ t)
    intro y hy
    apply hs.monotone t
    linarith [(abs_le.mp hy).1]

variable {p : Point}

theorem initial_mean (hs : Cumulative S) (hh : 0 < h) (hu : |u-p.2| ≤ 2*h)
    (ht : Fit S p d h ε) :
    |mean S h u p.1 - S p| ≤ 3*|d| *h + h*ε := by
  have he (y : ℝ) (hy : |y-u| ≤ h) : |S (p.1,y)-S p| ≤ 3*|d| *h+h*ε := by
    have he : |y-p.2| ≤ 3*h := by linarith [abs_sub_le y u p.2]
    apply (abs_sub_le _ (tangentLine S p d y) _).trans
    rw [tangentLine,add_sub_cancel_left,abs_mul]
    exact (add_le_add (ht y he) (mul_le_mul_of_nonneg_left he (abs_nonneg d))).trans_eq (by ring)
  apply abs_le.mpr
  constructor
  · apply le_sub_iff_add_le.mpr
    apply le_sample hh (hs.int hh _ _)
    exact fun y hy => (le_sub_iff_add_le.mp (abs_le.mp (he y hy)).1)
  · apply sub_le_iff_le_add.mpr
    apply sample_le hh (hs.int hh _ _)
    exact fun y hy => (sub_le_iff_le_add.mp (abs_le.mp (he y hy)).2)

theorem energy_bound (hs : Cumulative S) (hh : 0 < h) (ht : Fit S p d h ε) :
    sample h p.2 (fun y => (S (p.1,y)-tangentLine S p d y)^2) ≤ (h*ε)^2 := by
  have hf (y : ℝ) (hy : |y-p.2| ≤ h) :
      |(S (p.1,y)-tangentLine S p d y)^2| ≤ (h*ε)^2 := by
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (ht y (by linarith)) 2
  apply sample_le hh (sample_int hh _ hf)
  · exact fun y hy => (le_abs_self _).trans (hf y hy)
  · unfold tangentLine
    exact ((hs.measurable.comp (measurable_const.prodMk measurable_id)).sub
      (measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const)))).pow_const _

end Cumulative
end LSV.ProductMeasure.Forward
