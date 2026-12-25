module

public import Lane_Flux.Density
public import Lane_Flux.CellRoot

@[expose] public section

/-!
# §5. Lebesgue decomposition of the reference fluxes

We use bounded continuous coefficients on the whole line which agree with
u and u(1-u)/2 on [0,1]. The weighted reference measures and the values on
all cells are therefore unchanged.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace LSV.BernsteinGrid

def clipU (u : ℝ) := max 0 (min u 1)

lemma clipU_mem (u : ℝ) : clipU u ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

def hCoeff : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨clipU,by unfold clipU; fun_prop⟩ 1 (by
    intro x y
    rw [Real.dist_eq,abs_sub_le_iff]
    change clipU x - clipU y ≤ 1 ∧ clipU y - clipU x ≤ 1
    constructor <;> linarith [(clipU_mem x).1,(clipU_mem x).2,(clipU_mem y).1,(clipU_mem y).2])

def fCoeff : ℝ →ᵇ ℝ := (fixTime coeffTest 0) * (fixTime coeffTest 0)

lemma hCoeff_unit {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : hCoeff u = u := by
  change max 0 (min u 1) = u
  rw [min_eq_left hu.2,max_eq_right hu.1]

lemma fCoeff_unit {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    fCoeff u = (1/2:ℝ)*(1-u)*u := by
  change √(u*(1-u)/2) * √(u*(1-u)/2) = _
  rw [← sq,Real.sq_sqrt (div_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))
    (by norm_num))]
  ring

lemma hCoeff_nonneg (u : ℝ) : 0 ≤ hCoeff u := (clipU_mem u).1

lemma fCoeff_nonneg (u : ℝ) : 0 ≤ fCoeff u :=
  mul_nonneg (rootCoeff_nonneg _) (rootCoeff_nonneg _)

def gridRate (w : ST → ℝ) (v : ℝ → ℝ) (z : ST) := v z.2 * w z

def gridDensity (π μ : Measure ST) (w : ST → ℝ) (v : ℝ → ℝ) (z : ST) :=
  v z.2 * (w z * rootDensity π μ z)

variable {π μ : Measure ST} {w : ST → ℝ}

lemma gridRate_meas (hm : Measurable w) (v : ℝ →ᵇ ℝ) : Measurable (gridRate w v) :=
  (v.continuous.measurable.comp measurable_snd).mul hm

lemma gridDensity_meas (π μ : Measure ST) (hm : Measurable w) (v : ℝ →ᵇ ℝ) :
    Measurable (gridDensity π μ w v) :=
  (v.continuous.measurable.comp measurable_snd).mul (hm.mul (rootDensity_meas π μ))

lemma gridRate_nn (hw : ∀ x, 0 ≤ w x) {v : ℝ → ℝ} (hv : ∀ u, 0 ≤ v u) (z : ST) :
    0 ≤ gridRate w v z := mul_nonneg (hv _) (hw _)

lemma gridDensity_nn (π μ : Measure ST) (hw : ∀ x, 0 ≤ w x)
    {v : ℝ → ℝ} (hv : ∀ u, 0 ≤ v u) (z : ST) : 0 ≤ gridDensity π μ w v z :=
  mul_nonneg (hv _) (mul_nonneg (hw _) (density_nonneg _ _ _))

lemma gridRate_int (hi : Integrable w π) (v : ℝ →ᵇ ℝ) :
    Integrable (gridRate w v) π := by
  have h := hi.mul_bdd (c := ‖v‖)
    (v.continuous.comp continuous_snd).aestronglyMeasurable
    (ae_of_all _ fun z ↦ v.norm_coe_le_norm z.2)
  exact h.congr (ae_of_all _ (fun _ ↦ mul_comm _ _))

lemma gridDensity_int [IsFiniteMeasure π] [IsFiniteMeasure μ]
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w π) (v : ℝ →ᵇ ℝ) :
    Integrable (gridDensity π μ w v) μ :=
  gridRate_int (density_weighted_int hm (ae_of_all _ hw) (weighted_finite hi hw)) v

lemma abs_w_of_flux (hs : ∀ᵐ z ∂π, z.2 ∈ Ioo (0:ℝ) 1) (hm : Measurable w)
    (hac : rootFlux π w ≪ μ) : weighted π w ≪ μ := by
  apply Measure.AbsolutelyContinuous.trans _ hac
  apply weighted_ac_of_pos hm (fluxWeight_meas hm)
  filter_upwards [hs] with z hz
  intro h
  exact mul_pos (Real.sqrt_pos.mpr h) (Real.sqrt_pos.mpr
    (div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) (by norm_num)))

lemma gridDensity_measure [IsFiniteMeasure π] [IsFiniteMeasure μ]
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w π)
    (hac : weighted π w ≪ μ) {v : ℝ →ᵇ ℝ} (hv : ∀ u, 0 ≤ v u) :
    weighted μ (gridDensity π μ w v) = weighted π (gridRate w v) := by
  have h : weighted π (gridRate w v) ≪ μ := by
    apply Measure.AbsolutelyContinuous.trans _ hac
    apply weighted_ac_of_pos (gridRate_meas hm v) hm
    filter_upwards with z
    exact fun hz ↦ pos_of_mul_pos_right hz (hv _)
  have he := density_weighted_eq (gridRate_meas hm v)
    (ae_of_all μ (gridRate_nn hw hv)) (weighted_finite (gridRate_int hi v)
      (gridRate_nn hw hv)) h
  change weighted μ (fun x ↦ v x.2 * (w x * rootDensity π μ x)) = _
  simpa only [gridRate,mul_assoc] using he

lemma density_QF_root [IsFiniteMeasure π] [IsFiniteMeasure μ]
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) :
    ∀ᵐ z ∂μ, rootDensity π μ z * gridDensity π μ w fCoeff z =
      rootDensity (rootFlux π w) μ z ^ 2 := by
  filter_upwards [density_weighted (π := π) (fluxWeight_meas hm)
    (ae_of_all μ (fluxWeight_nn w))] with z hz
  rw [rootFlux,hz]
  change rootDensity π μ z * (rootCoeff z.2 * rootCoeff z.2 *
    (w z * rootDensity π μ z)) = (√(w z) * rootCoeff z.2 * rootDensity π μ z)^2
  rw [mul_pow,mul_pow,Real.sq_sqrt (hw z)]
  ring

lemma density_formula [IsFiniteMeasure π]
    (hs : ∀ᵐ z ∂π, z.2 ∈ Ioo (0:ℝ) 1) (μ : Measure ST) (w : ST → ℝ) :
    ∀ᵐ z ∂μ, gridDensity π μ w hCoeff z = z.2 * w z * rootDensity π μ z ∧
      gridDensity π μ w fCoeff z = (1/2:ℝ) * (1-z.2) * gridDensity π μ w hCoeff z := by
  filter_upwards [density_support μ hs] with z hz
  rcases (density_nonneg π μ z).eq_or_lt with h|h
  · simp [gridDensity,← h]
  have hu := Ioo_subset_Icc_self (hz h)
  simp only [gridDensity, hCoeff_unit hu, fCoeff_unit hu,mul_assoc,and_self]

end LSV.BernsteinGrid
