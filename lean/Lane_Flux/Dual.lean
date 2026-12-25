module

public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# §5. Extract a square-integrable density from the dual energy bound

This version uses the estimate on every continuous test rather than choosing
a weakly convergent subsequence. Approximation is in L¹ for the *sum* of
the two measures, before knowing absolute continuity. The resulting bound
is the same as for weak lower semicontinuity in L².
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace LSV.BernsteinGrid

variable {X : Type*} [TopologicalSpace X] [NormalSpace X] [MeasurableSpace X]
  [BorelSpace X] {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {K C : ℝ}

def DualEnergy (μ ν : Measure X) (K : ℝ) : Prop :=
  ∀ f : X →ᵇ ℝ, 2 * (∫ x, f x ∂ν) - (∫ x, f x ^ 2 ∂μ) ≤ K

omit [TopologicalSpace X] [NormalSpace X] [BorelSpace X] in
lemma bounded_Icc_int (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (hb : ∀ x, f x ∈ Icc 0 C) :
    Integrable f μ ∧ Integrable (fun x ↦ f x ^ 2) μ := by
  constructor
  · apply (integrable_const C).mono' hf.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
    exact (hb x).2
  · apply (integrable_const (C ^ 2)).mono' (hf.pow_const 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hb x).1 (hb x).2 2

lemma clip_control (hC : 0 ≤ C) {x y : ℝ} (hx : x ∈ Icc 0 C) :
    min C (max 0 y) ∈ Icc 0 C ∧
      |x - min C (max 0 y)| ≤ |x-y| := by
  refine ⟨⟨le_min hC (le_max_left _ _), min_le_left _ _⟩, ?_⟩
  rcases le_total 0 y with hy|hy
  · rw [max_eq_right hy]
    rcases le_total C y with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr hx.2),
        abs_of_nonpos (sub_nonpos.mpr (hx.2.trans h))]
      linarith
    · rw [min_eq_right h]
  · rw [max_eq_left hy, min_eq_right hC, sub_zero, abs_of_nonneg hx.1,
      abs_of_nonneg (sub_nonneg.mpr (hy.trans hx.1))]
    linarith

lemma dual_bounded [Measure.WeaklyRegular (μ + ν)] (h : DualEnergy μ ν K)
    {f : X → ℝ} (hf : Measurable f) (hC : 0 ≤ C) (hb : ∀ x, f x ∈ Icc 0 C) :
    2 * (∫ x, f x ∂ν) - (∫ x, f x ^ 2 ∂μ) ≤ K := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (2 + 2 * C)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨g, hg, _⟩ :=
    (bounded_Icc_int (μ+ν) hf hb).1.exists_boundedContinuous_integral_sub_le hδ
  let l : C(X, ℝ) := ⟨fun x ↦ min C (max 0 (g x)), by fun_prop⟩
  have hl (x : X) : l x ∈ Icc 0 C := (clip_control (y := g x) hC (hb x)).1
  let a := BoundedContinuousFunction.mkOfBound l C (by
    intro x y
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [(hl x).1, (hl x).2, (hl y).1, (hl y).2])
  have ha (x : X) : a x ∈ Icc 0 C := hl x
  have hd (x : X) : |f x - a x| ≤ ‖f x - g x‖ := by
    rw [Real.norm_eq_abs]
    exact (clip_control hC (hb x)).2
  have hgI (σ : Measure X) [IsFiniteMeasure σ] :
      Integrable (fun x ↦ ‖f x - g x‖) σ :=
    ((bounded_Icc_int σ hf hb).1.sub
      ((integrable_const ‖g‖).mono' g.continuous.aestronglyMeasurable
        (ae_of_all σ g.norm_coe_le_norm))).norm
  rw [integral_add_measure (hgI μ) (hgI ν)] at hg
  have m1 : (∫ x, f x ∂ν) - (∫ x, a x ∂ν) ≤ ∫ x, ‖f x-g x‖ ∂ν := by
    rw [← integral_sub (bounded_Icc_int ν hf hb).1
      (bounded_Icc_int ν a.continuous.measurable ha).1]
    exact integral_mono ((bounded_Icc_int ν hf hb).1.sub
      (bounded_Icc_int ν a.continuous.measurable ha).1) (hgI ν)
        (fun x ↦ (le_abs_self _).trans (hd x))
  have m2 : (∫ x, a x ^ 2 ∂μ) - (∫ x, f x ^ 2 ∂μ) ≤
      2*C * (∫ x, ‖f x-g x‖ ∂μ) := by
    have hi := (bounded_Icc_int μ a.continuous.measurable ha).2
    have hj := (bounded_Icc_int μ hf hb).2
    rw [← integral_sub hi hj, ← integral_const_mul]
    refine integral_mono (hi.sub hj) ((hgI μ).const_mul (2*C)) ?_
    intro x
    have hx : a x - f x ≤ ‖f x-g x‖ :=
      (abs_sub_le_iff.mp (hd x)).2
    change a x ^ 2 - f x ^ 2 ≤ 2 * C * ‖f x-g x‖
    calc
      _ = (a x + f x) * (a x - f x) := by ring
      _ ≤ _ := mul_le_mul (by linarith [(ha x).2, (hb x).2])
        (le_refl _) (norm_nonneg _) (by positivity) |>.trans' (mul_le_mul_of_nonneg_left
          hx (add_nonneg (ha x).1 (hb x).1))
  have hμ : 0 ≤ ∫ x, ‖f x-g x‖ ∂μ := integral_nonneg (fun _ ↦ norm_nonneg _)
  have hν : 0 ≤ ∫ x, ‖f x-g x‖ ∂ν := integral_nonneg (fun _ ↦ norm_nonneg _)
  have e : δ * (2 + 2*C) = ε := div_mul_cancel₀ ε (by positivity)
  nlinarith [h a, mul_nonneg hC hν, mul_le_mul_of_nonneg_right hg
    (show 0 ≤ 2 + 2*C by positivity)]

theorem DualEnergy.absolutelyContinuous [Measure.WeaklyRegular (μ + ν)]
    (h : DualEnergy μ ν K) : ν ≪ μ := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs he
  by_contra hn
  have hp : 0 < ν.real s := lt_of_le_of_ne measureReal_nonneg
    (fun hz ↦ hn ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 hz.symm))
  let D := (|K| + 1) / ν.real s
  have hD : 0 ≤ D := div_nonneg (by positivity) hp.le
  let f := s.indicator (fun _ : X ↦ D)
  have hb (x : X) : f x ∈ Icc 0 D := by
    by_cases hx : x ∈ s <;> simp [f,hx,hD]
  have hi := dual_bounded h (measurable_const.indicator hs) hD hb
  have heq : (fun x ↦ f x ^ 2) = s.indicator (fun _ ↦ D ^ 2) := by
    funext x
    by_cases hx : x ∈ s <;> simp [f,hx]
  change 2 * (∫ x, f x ∂ν) - (∫ x, f x ^ 2 ∂μ) ≤ K at hi
  rw [heq, integral_indicator_const (μ := μ) _ hs, smul_eq_mul,
     (measureReal_eq_zero_iff (measure_ne_top _ _)).2 he,
     integral_indicator_const (μ := ν) _ hs, smul_eq_mul,
     show ν.real s * D = |K| + 1 from mul_div_cancel₀ _ hp.ne'] at hi
  linarith [le_abs_self K,abs_nonneg K]

/-- The actual Borel density, with the harmless real value zero substituted
at the null set where the extended Radon--Nikodym derivative is infinite. -/
def rootDensity (ν μ : Measure X) (x : X) : ℝ := (ν.rnDeriv μ x).toReal

omit [TopologicalSpace X] [NormalSpace X] [BorelSpace X] in
lemma rootDensity_meas (ν μ : Measure X) : Measurable (rootDensity ν μ) :=
  (Measure.measurable_rnDeriv ν μ).ennreal_toReal

omit [TopologicalSpace X] [NormalSpace X] [BorelSpace X] in
lemma rootDensity_eq (hac : ν ≪ μ) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (rootDensity ν μ x)) = ν := by
  apply Eq.trans _ (Measure.withDensity_rnDeriv_eq ν μ hac)
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top ν μ] with x hx
  exact ENNReal.ofReal_toReal hx.ne

theorem DualEnergy.square_integrable [Measure.WeaklyRegular (μ + ν)]
    (h : DualEnergy μ ν K) :
    MemLp (rootDensity ν μ) 2 μ ∧
      (∫ x, rootDensity ν μ x ^ 2 ∂μ) ≤ K := by
  have hac := h.absolutelyContinuous
  let R := rootDensity ν μ
  have hm : Measurable R := rootDensity_meas _ _
  have hr (x : X) : 0 ≤ R x := ENNReal.toReal_nonneg
  let f (n : ℕ) (x : X) := min (R x) (n:ℝ)
  have hf (n : ℕ) : Measurable (f n) := hm.min measurable_const
  have hb (n : ℕ) (x : X) : f n x ∈ Icc 0 (n:ℝ) :=
    ⟨le_min (hr x) (Nat.cast_nonneg n), min_le_right _ _⟩
  have bound (n : ℕ) : (∫ x, f n x ^ 2 ∂μ) ≤ K := by
    have hq := dual_bounded h (hf n) (Nat.cast_nonneg n) (hb n)
    have hl : (∫ x, f n x ^ 2 ∂μ) ≤ ∫ x, f n x ∂ν := by
      rw [← integral_rnDeriv_smul (f := f n) hac]
      apply integral_mono (bounded_Icc_int μ (hf n) (hb n)).2
        ((integrable_rnDeriv_smul_iff hac).2 (bounded_Icc_int ν (hf n) (hb n)).1)
      intro x
      change f n x ^ 2 ≤ R x * f n x
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hb n x).1
    linarith
  let F (n : ℕ) (x : X) := ENNReal.ofReal (f n x ^ 2)
  have hF (n : ℕ) : Measurable (F n) := ((hf n).pow_const 2).ennreal_ofReal
  have hmono : Monotone F := by
    intro i j hij x
    apply ENNReal.ofReal_le_ofReal
    exact pow_le_pow_left₀ (hb i x).1 (min_le_min le_rfl (Nat.cast_le.mpr hij)) 2
  have hlim (x : X) : ENNReal.ofReal (R x ^ 2) = ⨆ n, F n x := by
    refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (hb n x).1 (min_le_left _ _) 2))
    obtain ⟨n,hn⟩ := exists_nat_gt (R x)
    exact le_iSup_of_le n (by simp [F,f,min_eq_left hn.le])
  have hI : (∫⁻ x, ENNReal.ofReal (R x ^ 2) ∂μ) ≤ ENNReal.ofReal K := by
    simp_rw [hlim]
    rw [lintegral_iSup hF hmono]
    apply iSup_le
    intro n
    change (∫⁻ x, ENNReal.ofReal (f n x ^ 2) ∂μ) ≤ ENNReal.ofReal K
    rw [← ofReal_integral_eq_lintegral_ofReal
      (bounded_Icc_int μ (hf n) (hb n)).2 (ae_of_all μ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (bound n)
  have hnn : 0 ≤ᵐ[μ] (fun x ↦ R x ^ 2) := ae_of_all μ fun _ ↦ sq_nonneg _
  have hi : Integrable (fun x ↦ R x ^ 2) μ :=
    ⟨(hm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).2 (hI.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn] at hI
  have hK : 0 ≤ K := (integral_nonneg (f := fun x ↦ f 0 x ^ 2)
    (fun _ ↦ sq_nonneg _)).trans (bound 0)
  exact ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi,
    (ENNReal.ofReal_le_ofReal_iff hK).1 hI⟩

end LSV.BernsteinGrid
