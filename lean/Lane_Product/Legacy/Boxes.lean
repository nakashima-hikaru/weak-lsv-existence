/- Forward-window auxiliary proof.
   Its use in the main proof is restricted to the upper bound for the narrowly continuous
   cumulative functions in §8, not to the full Radon assertion in §3. -/
/-
Actual integrals in (3.2)–(3.4). Haar averaging of data agrees exactly
with averaging against the space-time window, including for measures
singular with respect to space-time Lebesgue measure.
-/
module

public import Lane_Product.Legacy.Parabolic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace LSV.ProductMeasure.Forward
open Smoothing

instance volHaar : Measure.IsAddHaarMeasure (volume : Measure Point) := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

def rect (p : Point) (s w : ℝ) := Ioc p.1 s ×ˢ Icc (p.2-w) (p.2+w)
def finish (p : Point) (h : ℝ) := p.1 + h^2
def region (p : Point) (h : ℝ) := rect p (finish p h) h

theorem rect_measurable (p : Point) (s w : ℝ) : MeasurableSet (rect p s w) :=
  measurableSet_Ioc.prod measurableSet_Icc

theorem mem_rect {p q : Point} {s w : ℝ} :
    q ∈ rect p s w ↔ p.1 < q.1 ∧ q.1 ≤ s ∧ |q.2 - p.2| ≤ w := by
  rw [rect,mem_prod,mem_Ioc,mem_Icc,abs_le]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨h₁,h₂,by linarith,by linarith⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨⟨h₁,h₂⟩,by linarith,by linarith⟩

theorem time_shift (p q : Point) (h : ℝ) :
    p.1-q.1 ∈ Ico (-(h^2)) 0 ↔ q.1 ∈ Ioc p.1 (finish p h) := by
  simp only [finish,mem_Ico,mem_Ioc]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem space_shift (p q : Point) (w : ℝ) :
    p.2-q.2 ∈ Icc (-w) w ↔ q.2 ∈ Icc (p.2-w) (p.2+w) := by
  simp only [mem_Icc]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem spatial_reflect (p q : Point) (h : ℝ) :
    spatial h 0 (p.2-q.2) = spatial h p.2 q.2 := by
  rw [spatial,spatial,sub_zero,← neg_sub q.2 p.2,neg_div,base,
    bump.normed_neg]

variable {h : ℕ → ℝ} {hp : ∀ i, 0 < h i} {ht : Tendsto h atTop (𝓝 0)}

theorem avg_formula (k : Mollifier (volume : Measure Point)) (j : ℕ)
    (p : Point) (f : Point → ℝ) :
    k.avg f j p = ∫ q, k.K j (p-q) * f q := by
  unfold Mollifier.avg smooth density
  rw [integral_withDensity_eq_integral_toReal_smul (k.measurable j).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (k.nonneg j _), smul_eq_mul]
  rw [← integral_sub_left_eq_self (fun t => k.K j t * f (p-t)) volume p]
  simp_rw [sub_sub_cancel]

theorem mid_test (hp : ∀ i, 0 < h i) (ht : Tendsto h atTop (𝓝 0)) (j : ℕ)
    (p q : Point) (f : Point → ℝ) :
    (h j)^2 * ((middle h hp ht).K j (p-q) * f q) =
    (region p (h j)).indicator (fun x => spatial (h j) p.2 x.2 * f x) q := by
  change (h j)^2 * (timeLag (h j) (p.1-q.1) * spatial (h j) 0 (p.2-q.2) * f q) = _
  rw [timeLag,spatial_reflect]
  by_cases hs : q.1 ∈ Ioc p.1 (finish p (h j))
  · rw [indicator_of_mem ((time_shift _ _ _).mpr hs),← mul_assoc,← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (hp j).ne'),one_mul]
    by_cases hx : q.2 ∈ Icc (p.2-h j) (p.2+h j)
    · rw [indicator_of_mem (show q ∈ region p (h j) from ⟨hs,hx⟩)]
    · have he : q ∉ region p (h j) := fun hf => hx hf.2
      have hl : h j ≤ |q.2-p.2| := le_of_not_ge fun hu =>
        he (mem_rect.mpr ⟨hs.1,hs.2,hu⟩)
      rw [indicator_of_notMem he,(spatial_small (hp j) hl).1,zero_mul]
  · rw [indicator_of_notMem (mt (time_shift p q (h j)).mp hs),zero_mul,zero_mul,mul_zero,
      indicator_of_notMem (show q ∉ region p (h j) from fun hx => hs hx.1)]

theorem mid_average (hp : ∀ i, 0 < h i) (ht : Tendsto h atTop (𝓝 0))
    (j : ℕ) (p : Point) (f : Point → ℝ) :
    (h j)^2 * (middle h hp ht).avg f j p =
    ∫ q in region p (h j), spatial (h j) p.2 q.2 * f q := by
  rw [avg_formula,← integral_const_mul,← integral_indicator (show MeasurableSet (region p (h j)) from rect_measurable _ _ _)]
  exact integral_congr_ae (Eventually.of_forall fun q => mid_test hp ht j p q f)

theorem mid_measure (hp : ∀ i, 0 < h i) (ht : Tendsto h atTop (𝓝 0))
    (j : ℕ) (p : Point) (ν : Measure Point) :
    (h j)^2 * smooth ν ((middle h hp ht).K j) p =
    ∫ q in region p (h j), spatial (h j) p.2 q.2 ∂ν := by
  rw [smooth,← integral_const_mul,← integral_indicator (show MeasurableSet (region p (h j)) from rect_measurable _ _ _)]
  exact integral_congr_ae (Eventually.of_forall fun q => by
    simpa only [mul_one] using mid_test hp ht j p q (fun _ => 1))

theorem box_test (hp : ∀ i, 0 < h i) (ht : Tendsto h atTop (𝓝 0)) (j : ℕ)
    {a : ℝ} (ha : 0 < a) (p q : Point) (f : Point → ℝ) :
    (2*a*(h j)^3) * ((box h hp ht a ha).K j (p-q) * f q) =
    (rect p (finish p (h j)) (a*h j)).indicator f q := by
  change (2*a*(h j)^3) * (timeLag (h j) (p.1-q.1) * spaceBox (a*h j) (p.2-q.2) * f q) = _
  simp only [timeLag,spaceBox,rect,Set.indicator,time_shift,space_shift,mem_prod]
  split_ifs <;> first | grind | (have := hp j; field_simp)

theorem box_average (hp : ∀ i, 0 < h i) (ht : Tendsto h atTop (𝓝 0))
    (j : ℕ) {a : ℝ} (ha : 0 < a) (p : Point) (f : Point → ℝ) :
    (2*a*(h j)^3) * (box h hp ht a ha).avg f j p =
    ∫ q in rect p (finish p (h j)) (a*h j), f q := by
  rw [avg_formula,← integral_const_mul,← integral_indicator (rect_measurable _ _ _)]
  exact integral_congr_ae (Eventually.of_forall fun q => box_test hp ht j ha p q f)

end LSV.ProductMeasure.Forward
