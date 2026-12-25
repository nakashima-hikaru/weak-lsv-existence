/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
The auxiliary rigidity argument: identification of the actual normalizing mean, including
potentially infinite τ. Starting from the two density formulas and the
g-test inequality, this file does not require the mean of R to be finite.
-/
module

public import Lane_Rigidity.Symmetry
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal

namespace LSV.Rigidity

variable {α : Type*} [MeasurableSpace α]

def density (f : α → ℝ) (x : α) : ℝ≥0∞ := ENNReal.ofReal (f x)
def reciprocalPart (v a : α → ℝ) (x : α) : ℝ := (1 - a x) / v x
def pairTest (v a : α → ℝ) (p : α × α) : ℝ := g (v p.1) (v p.2) (a p.1) (a p.2)

/-- R=(1−a)τ/v, PiLaw=aτ together with constancy of a identify the normalizer
and the size-biased probability measure. -/
theorem normalize_density (τ R PiLaw : Measure α) [IsProbabilityMeasure R]
    [IsProbabilityMeasure PiLaw] {v a : α → ℝ} (hv : ∀ y, 0 < v y)
    (hm : Measurable v) (ha : Measurable a)
    (hR : R = τ.withDensity (density (reciprocalPart v a)))
    (hPiLaw : PiLaw = τ.withDensity (density a))
    {k : ℝ} (hk : ∀ᵐ y ∂τ, a y = k) :
    ∃ m : ℝ, 0 < m ∧ (∫⁻ y, density v y ∂R) = ENNReal.ofReal m ∧
      R.withDensity (density v) = ENNReal.ofReal m • PiLaw := by
  have hp : 0 < k := by
    by_contra! hx
    have hz : density a =ᵐ[τ] 0 := by
      filter_upwards [hk] with y hy
      exact ENNReal.ofReal_eq_zero.mpr (hy.le.trans hx)
    exact IsProbabilityMeasure.ne_zero PiLaw
      (hPiLaw.trans ((withDensity_congr_ae hz).trans withDensity_zero))
  have hq : k < 1 := by
    by_contra! hx
    have hz : density (reciprocalPart v a) =ᵐ[τ] 0 := by
      filter_upwards [hk] with y hy
      exact ENNReal.ofReal_eq_zero.mpr
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hx.trans hy.ge)) (hv y).le)
    exact IsProbabilityMeasure.ne_zero R
      (hR.trans ((withDensity_congr_ae hz).trans withDensity_zero))
  let m := (1-k)/k
  have hm' : 0 < m := div_pos (sub_pos.mpr hq) hp
  have hmR : Measurable (density (reciprocalPart v a)) :=
    ((measurable_const.sub ha).div hm).ennreal_ofReal
  have hmPiLaw : Measurable (density a) := ha.ennreal_ofReal
  have hmv : Measurable (density v) := hm.ennreal_ofReal
  have he : R.withDensity (density v) = ENNReal.ofReal m • PiLaw := by
    rw [hR, hPiLaw, ← withDensity_mul τ hmR hmv, ← withDensity_smul _ hmPiLaw]
    apply withDensity_congr_ae
    filter_upwards [hk] with y hy
    change ENNReal.ofReal ((1-a y)/v y) * ENNReal.ofReal (v y) =
      ENNReal.ofReal m * ENNReal.ofReal (a y)
    rw [hy, ← ENNReal.ofReal_mul (div_nonneg (sub_nonneg.mpr hq.le) (hv y).le),
      ← ENNReal.ofReal_mul hm'.le, div_mul_cancel₀ _ (hv y).ne']
    exact congrArg ENNReal.ofReal (div_mul_cancel₀ (1-k) hp.ne').symm
  refine ⟨m,hm',?_,he⟩
  have he' := congrArg (fun ν : Measure α => ν univ) he
  simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_apply, smul_eq_mul, measure_univ, mul_one] using he'

theorem integrable_pairTest {μ : Measure (α × α)} [IsFiniteMeasure μ]
    {v a : α → ℝ} (hv : ∀ y, 0 < v y) (hm : Measurable v)
    (ha : Measurable a) (hb : ∀ y, 0 ≤ a y ∧ a y ≤ 1) :
    Integrable (pairTest v a) μ := by
  have h : Measurable (pairTest v a) := by unfold pairTest g; fun_prop
  apply Integrable.of_bound h.aestronglyMeasurable 1
  refine Eventually.of_forall fun p => ?_
  have he : pairTest v a p = K (v p.1) (v p.2) (a p.2) (a p.1) := by
    unfold pairTest K g
    rw [add_comm (v p.2 * a p.1)]
  rw [Real.norm_eq_abs, he]
  have he' := K_mem (hv p.1) (hv p.2) (hb p.2) (hb p.1)
  rw [abs_of_nonneg he'.1]
  exact he'.2

/-- From the left-hand inequality in (4.3) and the density formulas,
obtain the full conclusion of the symmetrization, with m finite and positive. -/
theorem size_bias_of_pair_test (τ R PiLaw : Measure α) [SFinite τ]
    [IsProbabilityMeasure R] [IsProbabilityMeasure PiLaw] {v a : α → ℝ}
    (hv : ∀ y, 0 < v y) (hm : Measurable v) (ha : Measurable a)
    (hb : ∀ y, 0 ≤ a y ∧ a y ≤ 1)
    (hR : R = τ.withDensity (density (reciprocalPart v a)))
    (hPiLaw : PiLaw = τ.withDensity (density a))
    (hpair : (∫ p, pairTest v a p ∂R.prod PiLaw) ≤ ∫ y, a y ∂R) :
    ∃ m : ℝ, 0 < m ∧ (∫⁻ y, density v y ∂R) = ENNReal.ofReal m ∧
      R.withDensity (density v) = ENNReal.ofReal m • PiLaw := by
  have hτ : τ ≠ 0 := by
    intro he
    rw [he, withDensity_zero_left] at hPiLaw
    exact IsProbabilityMeasure.ne_zero PiLaw hPiLaw
  have hmR : Measurable (density (reciprocalPart v a)) :=
    ((measurable_const.sub ha).div hm).ennreal_ofReal
  have hmPiLaw : Measurable (density a) := ha.ennreal_ofReal
  let D := fun p : α × α => density (reciprocalPart v a) p.1 * density a p.2
  have hD : Measurable D := (hmR.comp measurable_fst).mul (hmPiLaw.comp measurable_snd)
  have hfin : ∀ᵐ p ∂τ.prod τ, D p < ∞ :=
    Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hprod : R.prod PiLaw = (τ.prod τ).withDensity D := by
    rw [hR,hPiLaw]
    exact prod_withDensity hmR hmPiLaw
  let f := fun p : α × α => pairTest v a p - a p.1
  have hi : Integrable (fun p : α × α => a p.1) (R.prod PiLaw) := by
    apply Integrable.of_bound (ha.comp measurable_fst).aestronglyMeasurable 1
    exact Eventually.of_forall fun p => by
      rw [Function.comp_apply,Real.norm_eq_abs, abs_of_nonneg (hb p.1).1]
      exact (hb p.1).2
  have hg : Integrable (pairTest v a) (R.prod PiLaw) := integrable_pairTest hv hm ha hb
  have hif : Integrable f (R.prod PiLaw) := hg.sub hi
  have hle : (∫ p, f p ∂R.prod PiLaw) ≤ 0 := by
    unfold f
    rw [integral_sub hg hi, integral_fun_fst, probReal_univ, one_smul]
    exact sub_nonpos.mpr hpair
  have he (p : α × α) : (D p).toReal • f p =
      oriented (v p.1) (v p.2) (a p.1) (a p.2) := by
    have hpos := div_nonneg (sub_nonneg.mpr (hb p.1).2) (hv p.1).le
    unfold D f density reciprocalPart pairTest
    rw [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos,
      ENNReal.toReal_ofReal (hb p.2).1, ← change_density (hv p.1) (hv p.2)]
    ring
  rw [hprod, integrable_withDensity_iff_integrable_smul' hD hfin] at hif
  rw [hprod, integral_withDensity_eq_integral_toReal_smul hD hfin] at hle
  simp_rw [he] at hif hle
  obtain ⟨k,hk⟩ := constant_density hτ v a hv hif hle
  exact normalize_density τ R PiLaw hv hm ha hR hPiLaw hk

end LSV.Rigidity
