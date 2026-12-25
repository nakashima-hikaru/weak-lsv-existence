module

public import LSV.GridReferenceEnergy
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# §5, gridCS. The cell inequality, including endpoints

All weights here are real-valued. The positive version of the base
mass is obtained from the open-interval support of the given probability.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace LSV.BernsteinGrid

def weighted {X : Type*} [MeasurableSpace X] (μ : Measure X) (w : X → ℝ) : Measure X :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (w x))

lemma weighted_finite {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℝ} (hi : Integrable w μ) (hw : ∀ x, 0 ≤ w x) :
    IsFiniteMeasure (weighted μ w) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all μ hw)]
  exact ENNReal.ofReal_ne_top

lemma weighted_support {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℝ} (hm : Measurable w) {p : X → Prop} (hs : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂weighted μ w, p x :=
  (ae_withDensity_iff hm.ennreal_ofReal).2 (hs.mono (fun _ h _ ↦ h))

lemma weighted_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℝ} (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (g : X → ℝ) :
    ∫ x, g x ∂weighted μ w = ∫ x, w x * g x ∂μ := by
  rw [weighted, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hw _), smul_eq_mul]

lemma sqrt_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → ℝ} (hi : Integrable w μ) (hw : ∀ x, 0 ≤ w x) :
    Integrable (fun x ↦ Real.sqrt (w x)) μ := by
  apply (hi.add (integrable_const (1:ℝ))).mono'
    (hi.aemeasurable.sqrt.aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  change √(w x) ≤ w x + 1
  nlinarith [Real.sq_sqrt (hw x), sq_nonneg (√(w x) - 1),hw x]

def rootCoeff (u : ℝ) : ℝ := √(u*(1-u)/2)

lemma rootCoeff_continuous : Continuous rootCoeff := by
  unfold rootCoeff
  fun_prop

lemma rootCoeff_nonneg (u : ℝ) : 0 ≤ rootCoeff u := Real.sqrt_nonneg _

lemma rootCoeff_le (u : ℝ) : rootCoeff u ≤ 1 := by
  unfold rootCoeff
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg (u-1/2)]⟩

lemma site_mem {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    site N k ∈ Icc (0:ℝ) 1 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  unfold site
  exact ⟨by positivity, (div_le_one hn).2 (by exact_mod_cast hk)⟩

lemma F_rootCoeff (L : Measure ℝ) {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    F L N k = N * rootCoeff (site N k) ^ 2 * mass L N k := by
  have hx := site_mem hN hk
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
  rw [rootCoeff, Real.sq_sqrt (div_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))
    (by norm_num))]
  unfold F H site
  field_simp

variable {q : Measure ℝ} [IsProbabilityMeasure q] {w : ℝ → ℝ}

omit [IsProbabilityMeasure q] in
lemma bin_weight_integrable (hq : ∀ᵐ u ∂q, u ∈ Ioo (0:ℝ) 1)
    (hi : Integrable w q) (N k : ℕ) :
    Integrable (fun u ↦ w u * bin N u k) q := by
  apply hi.mul_bdd (c := (1:ℝ)) (bin_continuous N k).aestronglyMeasurable
  filter_upwards [hq] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (bin_nonneg hu.1.le hu.2.le N k)]
  exact bin_le_one hu.1.le hu.2.le N k

theorem mass_CS (hq : ∀ᵐ u ∂q, u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ u, 0 ≤ w u) (hi : Integrable w q)
    {N k : ℕ} (hk : k ≤ N) :
    mass (weighted q (fun u ↦ √(w u))) N k ^ 2 ≤
      mass q N k * mass (weighted q w) N k := by
  let S := mass (weighted q (fun u ↦ √(w u))) N k
  let Q := mass q N k
  have hQ : 0 < Q := mass_pos hq hk
  have hS : S = ∫ u, √(w u) * bin N u k ∂q :=
    weighted_integral hm.sqrt (fun u ↦ Real.sqrt_nonneg _) _
  have hW : mass (weighted q w) N k = ∫ u, w u * bin N u k ∂q :=
    weighted_integral hm hw _
  have i₀ := bin_integrable (hq.mono (fun _ hx ↦ Ioo_subset_Icc_self hx)) N k
  have i₁ := bin_weight_integrable hq (sqrt_integrable hi hw) N k
  have i₂ := bin_weight_integrable hq hi N k
  have hpos : 0 ≤ ∫ u, Q^2 * (w u * bin N u k) -
        2*Q*S * (√(w u) * bin N u k) + S^2 * bin N u k ∂q := by
    apply integral_nonneg_of_ae
    filter_upwards [hq] with u hu
    change 0 ≤ Q^2 * (w u * bin N u k) -
      2*Q*S * (√(w u) * bin N u k) + S^2 * bin N u k
    calc
      0 ≤ (Q*√(w u)-S)^2 * bin N u k := mul_nonneg (sq_nonneg _)
        (bin_nonneg hu.1.le hu.2.le _ _)
      _ = _ := by
        rw [sub_sq, mul_pow, Real.sq_sqrt (hw u)]
        ring
  rw [integral_add (show Integrable (fun u ↦ Q^2 * (w u * bin N u k) -
      2*Q*S * (√(w u) * bin N u k)) q from (i₂.const_mul (Q^2)).sub (i₁.const_mul (2*Q*S))) (i₀.const_mul (S^2)),
      integral_sub (i₂.const_mul _) (i₁.const_mul _),
      integral_const_mul,integral_const_mul,integral_const_mul,← hS,← hW] at hpos
  change 0 ≤ Q ^ 2 * mass (weighted q w) N k - 2*Q*S*S + S^2*Q at hpos
  change S^2 ≤ Q * mass (weighted q w) N k
  apply le_of_mul_le_mul_left _ hQ
  linarith only [hpos]

theorem gridCS (hq : ∀ᵐ u ∂q, u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ u, 0 ≤ w u) (hi : Integrable w q)
    {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    (rootCoeff (site N k) * ((N:ℝ)*mass (weighted q (fun u ↦ √(w u))) N k))^2 ≤
      ((N:ℝ)*mass q N k) * F (weighted q w) N k := by
  rw [F_rootCoeff _ hN hk]
  have ht := mul_le_mul_of_nonneg_left (mass_CS hq hm hw hi hk)
    (show 0 ≤ (N:ℝ)^2 * rootCoeff (site N k)^2 by positivity)
  linarith only [ht]

theorem node_dual (hq : ∀ᵐ u ∂q, u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ u, 0 ≤ w u) (hi : Integrable w q)
    {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) (a : ℝ) :
    2 * (a * rootCoeff (site N k) * mass (weighted q (fun u ↦ √(w u))) N k) -
      (N:ℝ)⁻¹ * a ^ 2 ≤ mass q N k * F (weighted q w) N k := by
  have ht := gridCS hq hm hw hi hN hk
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sub, ← mul_assoc (N:ℝ) (N:ℝ)⁻¹, mul_inv_cancel₀ hn.ne']
  linarith only [ht, sq_nonneg (a-rootCoeff (site N k) *
    ((N:ℝ) * mass (weighted q (fun u ↦ √(w u))) N k))]

end LSV.BernsteinGrid
