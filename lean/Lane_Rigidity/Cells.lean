/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
The auxiliary rigidity argument, construction of the matrix of cell averages.
The real division convention gives zero on null cells.
-/
module

public import Lane_Rigidity.Pairing
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

noncomputable section
open MeasureTheory Filter Matrix Set
open scoped ENNReal

namespace LSV.Rigidity

variable {ι : Type*} [Fintype ι]

/-- Diagonal congruence, including the zero-mass convention. -/
theorem psd_normalize {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (d : ι → ℝ) :
    (Matrix.of fun i j => A i j / (d i * d j)).PosSemidef := by
  classical
  let B := Matrix.diagonal (fun i => (d i)⁻¹)
  have hb : B.IsHermitian := Matrix.IsHermitian.ext fun i j => by
    by_cases hij : i = j
    · subst j; simp [B]
    · simp [B, Matrix.diagonal, hij, Ne.symm hij]
  have he : Matrix.of (fun i j => A i j / (d i * d j)) = B * A * B := by
    ext i j
    unfold B
    rw [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp [div_eq_mul_inv, mul_comm, mul_assoc]
  rw [he]
  have hh := hA.conjTranspose_mul_mul_same B
  rwa [hb.eq] at hh

variable {α : Type*} [MeasurableSpace α] [MeasurableSpace ι] [MeasurableSingletonClass ι]

def fibre (c : α → ι) (i : ι) : Set α := c ⁻¹' {i}

def rawCell (κ : Measure α) (K : α × α → ℝ) (c : α → ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∫ p in fibre c i ×ˢ fibre c j, K p ∂κ.prod κ

def avgCell (κ : Measure α) (K : α × α → ℝ) (c : α → ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => rawCell κ K c i j / (κ.real (fibre c i) * κ.real (fibre c j))

omit [Fintype ι] in
theorem fibre_measurable {c : α → ι} (hc : Measurable c) (i : ι) :
    MeasurableSet (fibre c i) := hc (measurableSet_singleton _)

omit [Fintype ι] in
theorem integral_rawCell (κ : Measure α) [IsFiniteMeasure κ]
    {K : α × α → ℝ} (hm : Measurable K) (hn : ∀ p, 0 ≤ K p)
    {c : α → ι} (hc : Measurable c) :
    rawCell κ K c =
      cellDefect ((κ.prod κ).withDensity (fun p => ENNReal.ofReal (K p))) 0 c := by
  have hp : Measurable (pairLabel c) :=
    (hc.comp measurable_fst).prodMk (hc.comp measurable_snd)
  ext i j
  have he : pairLabel c ⁻¹' {(i,j)} = fibre c i ×ˢ fibre c j := by
    ext p; simp [pairLabel,fibre]
  have hs := (fibre_measurable hc i).prod (fibre_measurable hc j)
  simp [rawCell, cellDefect, Measure.real]
  rw [Measure.map_apply hp (measurableSet_singleton _), he, withDensity_apply _ hs,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hm.aestronglyMeasurable]

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem rawCell_symmetric (κ : Measure α) [IsFiniteMeasure κ]
    {K : α × α → ℝ} (hs : ∀ p, K p.swap = K p) (c : α → ι) :
    (rawCell κ K c).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  have h := setIntegral_prod_swap (μ := κ) (ν := κ) (fibre c i) (fibre c j) K
  simp_rw [hs] at h
  simpa [rawCell] using h

/-- Evaluate the kernel quadratic form on all piecewise-constant
functions before dividing by the masses. -/
theorem avgCell_psd (κ : Measure α) [IsFiniteMeasure κ]
    {K : α × α → ℝ} (hm : Measurable K) (hn : ∀ p, 0 ≤ K p)
    (hs : ∀ p, K p.swap = K p) (hi : Integrable K (κ.prod κ))
    {c : α → ι} (hc : Measurable c)
    (hq : ∀ z : ι → ℝ, 0 ≤ ∫ p, K p * (z (c p.1) * z (c p.2)) ∂κ.prod κ) :
    (avgCell κ K c).PosSemidef := by
  let D := fun p => ENNReal.ofReal (K p)
  have : IsFiniteMeasure ((κ.prod κ).withDensity D) :=
    isFiniteMeasure_withDensity ((hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall hn)).mp hi.hasFiniteIntegral).ne
  have hraw : (rawCell κ K c).PosSemidef := by
    have hsym := rawCell_symmetric κ hs c
    rw [integral_rawCell κ hm hn hc] at hsym ⊢
    refine psd_cellDefect _ _ hc hsym ?_
    intro z
    rw [integral_zero_measure,
      integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
        (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simp_rw [ENNReal.toReal_ofReal (hn _), smul_eq_mul]
    exact hq z
  exact psd_normalize hraw (fun i => κ.real (fibre c i))

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem rectangle_mass (κ : Measure α) [IsFiniteMeasure κ] (c : α → ι) (i j : ι) :
    (κ.prod κ).real (fibre c i ×ˢ fibre c j) =
      κ.real (fibre c i) * κ.real (fibre c j) := by
  simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]

omit [Fintype ι] in
theorem avgCell_interval (κ : Measure α) [IsFiniteMeasure κ]
    {K : α × α → ℝ} (hi : Integrable K (κ.prod κ))
    {c : α → ι} (hc : Measurable c) {i j : ι}
    (hi' : 0 < κ.real (fibre c i)) (hj' : 0 < κ.real (fibre c j))
    {l u : ℝ} (hlu : ∀ p ∈ fibre c i ×ˢ fibre c j, l ≤ K p ∧ K p ≤ u) :
    l ≤ avgCell κ K c i j ∧ avgCell κ K c i j ≤ u := by
  have hrect := (fibre_measurable hc i).prod (fibre_measurable hc j)
  have hd := mul_pos hi' hj'
  have hlo := setIntegral_mono_on (integrable_const l) hi.integrableOn hrect
    (fun p hp => (hlu p hp).1)
  have hhi := setIntegral_mono_on hi.integrableOn (integrable_const u) hrect
    (fun p hp => (hlu p hp).2)
  rw [setIntegral_const, rectangle_mass, smul_eq_mul, mul_comm _ l] at hlo
  rw [setIntegral_const, rectangle_mass, smul_eq_mul, mul_comm _ u] at hhi
  exact ⟨(le_div_iff₀ hd).mpr hlo,(div_le_iff₀ hd).mpr hhi⟩

omit [Fintype ι] in
theorem avgCell_bound (κ : Measure α) [IsFiniteMeasure κ]
    {K : α × α → ℝ} (hi : Integrable K (κ.prod κ)) (hb : ∀ p, 0 ≤ K p ∧ K p ≤ 1)
    {c : α → ι} (hc : Measurable c) (i j : ι) : ‖avgCell κ K c i j‖ ≤ 1 := by
  by_cases hi' : κ.real (fibre c i) = 0
  · simp [avgCell,hi']
  by_cases hj' : κ.real (fibre c j) = 0
  · simp [avgCell,hj']
  have h := avgCell_interval κ hi hc
    (lt_of_le_of_ne measureReal_nonneg (Ne.symm hi'))
    (lt_of_le_of_ne measureReal_nonneg (Ne.symm hj')) (fun p _ => hb p)
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

end LSV.Rigidity
