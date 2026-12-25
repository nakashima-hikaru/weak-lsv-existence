/- Forward-window auxiliary proof.
   Its use in the main proof is restricted to the upper bound for the narrowly continuous
   cumulative functions in §8, not to the full Radon assertion in §3. -/
/-
Numerical factors and pointwise residual estimates in the proof of Lemma 3.1.
All bounds use exactly the time direction and spatial radii of the paper.
-/
module

public import Lane_Product.Legacy.Boxes

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace LSV.ProductMeasure.Forward
open Smoothing

variable {p q : Point} {s w r : ℝ} {V b : Point → ℝ}

instance rect_finite (p : Point) (s w : ℝ) :
    IsFiniteMeasure (volume.restrict (rect p s w)) := by
  apply isFiniteMeasure_restrict.mpr
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) (_ ×ˢ _) ≠ ⊤
  rw [Measure.prod_prod,Real.volume_Ioc,Real.volume_Icc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

def cost (V b : Point → ℝ) (z h : ℝ) (q : Point) :=
  |V q-z| + h * |b q|

theorem cost_nonneg (V b : Point → ℝ) (z : ℝ) {h : ℝ} (hh : 0 < h) (q : Point) :
    0 ≤ cost V b z h q :=
  add_nonneg (abs_nonneg _) (mul_nonneg hh.le (abs_nonneg _))

theorem cost_int (iv : Integrable V) (ib : Integrable b) {z h : ℝ} :
    IntegrableOn (cost V b z h) (rect p s w) := by
  unfold IntegrableOn
  exact (iv.restrict.sub (integrable_const z)).abs.add (ib.abs.restrict.const_mul h)

theorem box_cost {h : ℕ → ℝ} (hp : ∀ i, 0 < h i) (ht : Tendsto h atTop (𝓝 0))
    (j : ℕ) {a : ℝ} (ha : 0 < a) (p : Point)
    (iv : Integrable V) (ib : Integrable b) :
    (∫ q in rect p (finish p (h j)) (a*h j), cost V b (V p) (h j) q) =
      (2*a*(h j)^3) * (box h hp ht a ha).err V b h j p := by
  let μ := volume.restrict (rect p (finish p (h j)) (a*h j))
  have h₀ : Integrable (fun q => |V q-V p|) μ :=
    (iv.restrict.sub (integrable_const (V p))).abs
  have h₁ : Integrable (fun q => |b q|) μ := ib.abs.restrict
  have he : (box h hp ht a ha).osc V j p =
      (box h hp ht a ha).avg (fun q => |V q-V p|) j p := by
    simp only [Mollifier.osc,Mollifier.avg,smooth,Real.norm_eq_abs]
  unfold cost Mollifier.err
  rw [he,mul_add,mul_left_comm _ (h j), box_average hp ht j ha,
      integral_add h₀ (h₁.const_mul (h j)), integral_const_mul]
  simp only [Real.norm_eq_abs]
  rw [box_average hp ht j ha]

theorem rect_subset {s' w' : ℝ} (hs : s ≤ s') (hw : w ≤ w') :
    rect p s w ⊆ rect p s' w' := by
  intro q hq
  rw [mem_rect] at hq ⊢
  exact ⟨hq.1,hq.2.1.trans hs,hq.2.2.trans hw⟩

theorem shifted_subset {h u : ℝ} (hu : |u-p.2| ≤ 2*h) (hs : s ≤ finish p h) :
    rect (p.1,u) s h ⊆ rect p (finish p h) (3*h) := by
  intro q hq
  rw [mem_rect] at hq ⊢
  exact ⟨hq.1,hq.2.1.trans hs,by
    have hx : |q.2-u| ≤ h := hq.2.2
    linarith [abs_sub_le q.2 u p.2]⟩

def flowRate (V b : Point → ℝ) (z h u : ℝ) (q : Point) :=
  -(V q-z) * slope h u q.2 + b q * spatial h u q.2

theorem rate_bound (V b : Point → ℝ) (z u : ℝ) {h C : ℝ} (hh : 0 < h)
    (hc : ∀ y, |spatial h u y| ≤ C/h ∧ |slope h u y| ≤ C/h^2) (q : Point) :
    |flowRate V b z h u q| ≤ (C/h^2) * cost V b z h q := by
  unfold flowRate cost
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_neg,mul_add,mul_comm _ |V q-z|,← mul_assoc _ h,
    show C / h^2 * h = C/h by field_simp,mul_comm _ |b q|]
  exact add_le_add (mul_le_mul_of_nonneg_left (hc _).2 (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hc _).1 (abs_nonneg _))

theorem flow_estimate (iv : Integrable V) (ib : Integrable b)
    {h C u : ℝ} (hh : 0 < h) (hc : 0 < C)
    (hb : ∀ y, |spatial h u y| ≤ C/h ∧ |slope h u y| ≤ C/h^2)
    (z : ℝ) (hu : |u-p.2| ≤ 2*h) (hs : s ≤ finish p h) :
    |∫ q in rect (p.1,u) s h, flowRate V b z h u q| ≤
      (C/h^2) * ∫ q in rect p (finish p h) (3*h), cost V b z h q := by
  rw [← Real.norm_eq_abs,← integral_const_mul]
  have H : IntegrableOn (fun q => (C/h^2) * cost V b z h q) (rect p (finish p h) (3*h)) :=
    (cost_int (z := z) (h := h) (s := finish p h) (w := 3*h) (p := p)
    iv ib).const_mul (C/h^2)
  apply le_trans (norm_integral_le_of_norm_le (H.mono_set (shifted_subset hu hs)) ?_)
  · exact setIntegral_mono_set H (Eventually.of_forall fun q =>
      mul_nonneg (by positivity) (cost_nonneg _ _ _ hh q)) (Eventually.of_forall fun _ hx => shifted_subset hu hs hx)
  · exact Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs]; exact rate_bound _ _ _ _ hh hb q

end LSV.ProductMeasure.Forward
