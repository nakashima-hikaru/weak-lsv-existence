/-
Finite positive labels, with possible coincidences. We work with
actual probability measures, rather than assuming that values against
a countable list of test functions determine a measurable kernel.
-/
module

public import Lane_Rigidity.KernelRigidity

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.GridKernel
open Young

variable {ι : Type*} [Fintype ι] {X : Type*} [MeasurableSpace X]

def atomLaw (v : ι → V) (p : ι → ℝ) : Measure V :=
  ∑ i, ENNReal.ofReal (p i) • Measure.dirac (v i)

theorem atom_meas {v : X → ι → V} {p : X → ι → ℝ}
    (hv : ∀ i, Measurable (fun x => v x i)) (hp : ∀ i, Measurable (fun x => p x i)) :
    Measurable (fun x => atomLaw (v x) (p x)) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [atomLaw, sum_apply,smul_apply,smul_eq_mul]
  exact Finset.measurable_fun_sum _ fun i _ => (hp i).ennreal_ofReal.mul
    ((Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp (hv i)))

theorem atom_prob (v : ι → V) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    IsProbabilityMeasure (atomLaw v p) := by
  rw [isProbabilityMeasure_iff]
  simp only [atomLaw, sum_apply, smul_apply, measure_univ, smul_eq_mul,
    mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i),hs,ENNReal.ofReal_one]

theorem atom_int (v : ι → V) (p : ι → ℝ) (f : V → ℝ) :
    Integrable f (atomLaw v p) := by
  apply integrable_finsetSum_measure.mpr
  exact fun _ _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem atom_test (v : ι → V) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (f : V → ℝ) :
    (∫ y, f y ∂atomLaw v p) = ∑ i, p i * f (v i) := by
  have hi := integrable_finsetSum_measure.mp (atom_int v p f)
  rw [atomLaw,integral_finsetSum_measure hi]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hp i), smul_eq_mul]

theorem atom_moment (v : ι → V) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (∫⁻ y, ENNReal.ofReal y.val ∂atomLaw v p) =
      ENNReal.ofReal (∑ i, p i * (v i).val) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (atom_int v p (fun y => y.val))
    (Eventually.of_forall fun y => y.property.le)]
  rw [atom_test v hp]

theorem bias_test {R : Kernel X V} {x : X}
    (hx : 0 < firstMoment R x ∧ firstMoment R x < ⊤) (f : V → ℝ) :
    kernelTest (biasKernel R) f x =
      kernelTest R (fun y => y.val * f y) x / (firstMoment R x).toReal := by
  have hm : Measurable (fun y : V => ENNReal.ofReal y.val) :=
    measurable_subtype_coe.ennreal_ofReal
  change (∫ y, f y ∂biasMeasure R x) = _
  rw [biasMeasure, ite_eq_left hx]
  change (∫ y, f y ∂(firstMoment R x)⁻¹ •
    (R x).withDensity (fun y => ENNReal.ofReal y.val)) = _
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),div_eq_inv_mul]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun y => by
    simp only [ENNReal.toReal_ofReal y.property.le, smul_eq_mul])

end LSV.GridKernel
