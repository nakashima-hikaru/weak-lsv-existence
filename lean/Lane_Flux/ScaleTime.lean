module

public import LSV.Statement
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal
namespace LSV.BernsteinGrid

/-!
# Theorem 1.1. Linear time change, including pathwise Itô sums

All substitutions are finite-horizon substitutions for deterministic
Lebesgue time. In particular they do not need integrability in expectation
or continuity of the coefficients at sampled times.
-/

variable {a T U : ℝ}

lemma scaleTime_embedding (ha : 0 < a) : MeasurableEmbedding (fun t : ℝ ↦ a*t) :=
  (Homeomorph.mulLeft₀ a ha.ne').toMeasurableEquiv.measurableEmbedding

lemma scaleTime_map (ha : 0 < a) (E : Set ℝ) :
    (volume.restrict ((a*·) ⁻¹' E)).map (a*·) = ENNReal.ofReal (a⁻¹) • volume.restrict E := by
  ext S hS
  rw [Measure.map_apply (measurable_const_mul a) hS,
    Measure.restrict_apply ((measurable_const_mul a) hS),← preimage_inter,
    Real.volume_preimage_mul_left ha.ne',abs_of_pos (inv_pos.mpr ha),smul_apply,
    Measure.restrict_apply hS,smul_eq_mul]

lemma scaleTime_Ioc (ha : 0 < a) (s t : ℝ) :
    (a*·) ⁻¹' Ioc (a*s) (a*t) = Ioc s t := by
  ext u
  simp only [mem_preimage,mem_Ioc,mul_lt_mul_iff_right₀ ha,mul_le_mul_iff_right₀ ha]

lemma scaleTime_dt (ha : 0 < a) (he : a*U = T) :
    (dt U).map (a*·) = ENNReal.ofReal (a⁻¹) • dt T := by
  have h := scaleTime_map ha (Ioc (a*0) (a*U))
  rw [scaleTime_Ioc ha,mul_zero,he] at h
  exact h

lemma scaleTime_int (ha : 0 < a) (he : a*U = T) {f : ℝ → ℝ} (hf : Integrable f (dt T)) :
    Integrable (fun t ↦ f (a*t)) (dt U) := by
  apply (scaleTime_embedding ha).integrable_map_iff.mp
  rw [scaleTime_dt ha he]
  exact hf.smul_measure ENNReal.ofReal_ne_top

lemma scaleTime_integral (ha : 0 < a) (s t : ℝ) (f : ℝ → ℝ) :
    (∫ v in Ioc s t, f (a*v)) = a⁻¹ * ∫ v in Ioc (a*s) (a*t), f v := by
  have h := scaleTime_map ha (Ioc (a*s) (a*t))
  rw [scaleTime_Ioc ha] at h
  rw [← (scaleTime_embedding ha).integral_map f,h,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr ha).le,smul_eq_mul]

lemma scaleTime_drift (ha : 0 < a) (t : ℝ) (f : ℝ → ℝ) :
    (∫ v, a * f (a*v) ∂dt t) = ∫ v, f v ∂dt (a*t) := by
  rw [dt,dt,integral_const_mul,scaleTime_integral ha,mul_zero,mul_inv_cancel_left₀ ha.ne']

lemma scaleTime_integral_sq (ha : 0 < a) (t : ℝ) (f : ℝ → ℝ) :
    (∫ v, (√a * f (a*v))^2 ∂dt t) = ∫ v, f v ^2 ∂dt (a*t) := by
  simp only [mul_pow,Real.sq_sqrt ha.le]
  exact scaleTime_drift ha t (fun v ↦ f v ^ 2)

lemma scaleTime_square_int (ha : 0 < a) (he : a*U = T) {f : ℝ → ℝ}
    (hf : Integrable (fun v ↦ f v ^ 2) (dt T)) :
    Integrable (fun v ↦ (√a * f (a*v))^2) (dt U) := by
  simp only [mul_pow,Real.sq_sqrt ha.le]
  exact (scaleTime_int ha he hf).const_mul a

lemma scaleTime_mean (ha : 0 < a) (f : ℝ → ℝ) (δ : ℝ) (k : ℕ) :
    meanBefore (fun v ↦ √a * f (a*v)) δ k = √a * meanBefore f (a*δ) k := by
  by_cases hk : k = 0
  · simp [meanBefore,hk]
  rw [meanBefore,meanBefore,ite_eq_right hk,ite_eq_right hk,integral_const_mul,scaleTime_integral ha,
    mul_left_comm a ((k:ℝ)-1) δ,mul_left_comm a (k:ℝ) δ]
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma scaleTime_ito (ha : 0 < a) (f W : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    itoSum (fun v ↦ √a * f (a*v)) (fun v ↦ (√a)⁻¹ * W (a*v)) t n =
      itoSum f W (a*t) n := by
  unfold itoSum
  simp only [mul_div_assoc]
  apply Finset.sum_congr rfl
  intro k _
  rw [scaleTime_mean ha,mul_left_comm a ((k:ℝ)+1),mul_left_comm a (k:ℝ),
    ← mul_sub,mul_mul_mul_comm (√a),mul_inv_cancel₀ (Real.sqrt_pos.mpr ha).ne',one_mul]

end LSV.BernsteinGrid
