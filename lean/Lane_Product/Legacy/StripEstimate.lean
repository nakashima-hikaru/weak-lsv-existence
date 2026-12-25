/- Forward-window auxiliary proof.
   Its use in the main proof is restricted to the upper bound for the narrowly continuous
   cumulative functions in §8, not to the full Radon assertion in §3. -/
/-
Lemma 3.1. Conditional on the primitive tested against the two spatial
translates, obtain the entire parabolic oscillation estimate (3.4) and
the quantitative remainder in the last display of its proof.
-/
module

public import Lane_Product.Legacy.SpatialMean
public import Lane_Product.Legacy.ScaledErrors

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace LSV.ProductMeasure.Forward
open Smoothing
variable {S V b : Point → ℝ} {p q : Point} {d ε h C : ℝ}

def Size (C h : ℝ) : Prop :=
  ∀ u y, |spatial h u y| ≤ C/h ∧ |slope h u y| ≤ C/h^2

def Shifted (S V b : Point → ℝ) (p : Point) (h : ℝ) : Prop :=
  ∀ᵐ w ∂(volume : Measure Point).restrict (region p h), ∀ u : ℝ, |u-p.2| ≤ 2*h →
    mean S h u w.1 - mean S h u p.1 =
      ∫ q in rect (p.1,u) w.1 h, flowRate V b (V p) h u q

theorem strip_envelope (hs : Cumulative S) (iv : Integrable V) (ib : Integrable b)
    (hh : 0 < h) (hc : 0 < C) (hb : Size C h) (hshift : ∀ u : ℝ, |u-p.2| ≤ 2*h →
      mean S h u q.1 - mean S h u p.1 =
        ∫ z in rect (p.1,u) q.1 h, flowRate V b (V p) h u z)
    (ht : Fit S p d h ε) (hq : q ∈ region p h) :
    |S q - tangentLine S p d q.2| / h ≤
    4*|d|+ε + ((C/h^2) * ∫ z in rect p (finish p h) (3*h), cost V b (V p) h z)/h := by
  let Δ := (C/h^2) * ∫ z in rect p (finish p h) (3*h), cost V b (V p) h z
  have hr : p.1 < q.1 ∧ q.1 ≤ finish p h ∧ |q.2-p.2| ≤ h := mem_rect.mp hq
  have hmean (u : ℝ) (hu : |u-p.2| ≤ 2*h) :
      |mean S h u q.1 - S p| ≤ 3*|d| *h + h*ε + Δ := by
    apply (abs_sub_le _ (mean S h u p.1) _).trans
    rw [hshift u hu,add_comm]
    exact add_le_add (hs.initial_mean hh hu ht) (flow_estimate iv ib hh hc (hb u)
      (V p) hu hr.2.1)
  obtain ⟨hl,hw⟩ := hs.squeeze hh q.1 hr.2.2
  apply envelope (c := S p) hh hl hw
  · rw [tangentLine,add_sub_cancel_left,abs_mul]
    exact mul_le_mul_of_nonneg_left hr.2.2 (abs_nonneg _)
  · rw [← neg_sub]
    exact neg_le.mp (abs_le.mp (hmean _ (by
      rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (by positivity)]))).1
  · exact (abs_le.mp (hmean _ (by rw [add_sub_cancel_left,abs_of_pos (by positivity)]))).2

def remainder (S V b : Point → ℝ) (p : Point) (d h : ℝ) :=
  ∫ q in region p h, (S q - tangentLine S p d q.2) * flowRate V b (V p) h p.2 q

theorem rem_bound (iv : Integrable V) (ib : Integrable b)
    (hh : 0 < h) (_hc : 0 < C) (hb : Size C h) {R : ℝ} (hr : 0 ≤ R)
    (hen : ∀ᵐ q ∂(volume : Measure Point).restrict (region p h), |S q-tangentLine S p d q.2| ≤ R*h) :
    remainder S V b p d h ≤ (R*h)*(C/h^2) * ∫ q in region p h, cost V b (V p) h q := by
  apply (le_abs_self _).trans
  rw [remainder,← Real.norm_eq_abs,← integral_const_mul]
  have hi := (cost_int (p := p) (s := finish p h) (w := h) (z := V p) (h := h) iv ib).const_mul
    (R*h*(C/h^2))
  apply norm_integral_le_of_norm_le hi
  filter_upwards [hen] with q hq
  rw [Real.norm_eq_abs,abs_mul,mul_assoc (R*h)]
  exact mul_le_mul hq (rate_bound _ _ _ _ hh (hb _) q) (abs_nonneg _) (by positivity)

theorem err_nonneg (k : Mollifier (volume : Measure Point)) (V b : Point → ℝ)
    {h : ℕ → ℝ} (hp : ∀ i, 0 < h i) (i : ℕ) (p : Point) :
    0 ≤ k.err V b h i p :=
  add_nonneg (integral_nonneg fun _ => norm_nonneg _)
    (mul_nonneg (hp _).le (integral_nonneg fun _ => norm_nonneg _))

theorem quantitative (hs : Cumulative S) (iv : Integrable V) (ib : Integrable b)
    {h : ℕ → ℝ} (hp : ∀ i, 0 < h i) (ht : Tendsto h atTop (𝓝 0)) (i : ℕ)
    (hc : 0 < C) (hb : Size C (h i)) (hshift : Shifted S V b p (h i))
    (hε : 0 < ε) (hf : Fit S p d (h i) ε) :
    remainder S V b p d (h i) / (h i)^2 ≤
      2*C*(4*|d|+ε+6*C*(box h hp ht 3 (by norm_num)).err V b h i p) *
        (box h hp ht 1 zero_lt_one).err V b h i p := by
  let L := (box h hp ht 3 (by norm_num)).err V b h i p
  let R := 4*|d|+ε+6*C*L
  have e : 0 ≤ L := err_nonneg _ V b hp i p
  have he : 0 ≤ R := by unfold R; positivity
  have env : ∀ᵐ q ∂(volume : Measure Point).restrict (region p (h i)),
      |S q-tangentLine S p d q.2| ≤ R*h i := by
    filter_upwards [hshift, ae_restrict_mem
      (show MeasurableSet (region p (h i)) from rect_measurable _ _ _)] with q hq₀ hq
    apply (div_le_iff₀ (hp i)).mp
    apply (strip_envelope hs iv ib (hp i) hc hb hq₀ hf hq).trans_eq
    rw [box_cost hp ht i (by norm_num : (0:ℝ)<3) p iv ib]
    change 4*|d|+ε + (C / h i ^ 2 * (2*3*h i ^ 3*L)) / h i = R
    unfold R
    have := hp i
    field_simp
    ring
  have hj := div_le_div_of_nonneg_right (rem_bound iv ib (hp i) hc hb he env)
    (sq_nonneg (h i))
  have hx := box_cost hp ht i zero_lt_one p iv ib
  rw [one_mul] at hx
  apply hj.trans_eq
  rw [region,hx]
  change R * h i * _ * _ / _ = 2*C*R*_
  have := hp i
  field_simp

end LSV.ProductMeasure.Forward
