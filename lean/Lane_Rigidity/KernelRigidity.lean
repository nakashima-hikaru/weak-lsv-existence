/-
Theorem 4.1 of the accompanying paper, with mathlib Markov kernels.
No regularity of the base space is required. The actual prelimit
size-bias kernel is constructed, not postulated. All moments use
nonnegative extended integrals; convergence in measure concerns the
finite real representatives, which agree a.e. with the moments.
-/
module

public import Lane_Rigidity.Rigidity41

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Young
open Rigidity
variable {X : Type*} [MeasurableSpace X]

def kernelLaw (R : Kernel X V) [IsMarkovKernel R] (x : X) : ProbabilityMeasure V :=
  ⟨R x,inferInstance⟩

theorem kernelLaw_measurable (R : Kernel X V) [IsMarkovKernel R] :
    Measurable (kernelLaw R) := R.measurable.subtype_mk

/-- The raw first moment is computed before any truncation or normalization. -/
def firstMoment (R : Kernel X V) (x : X) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal v.val ∂R x

theorem firstMoment_measurable (R : Kernel X V) : Measurable (firstMoment R) :=
  (Measure.measurable_lintegral measurable_subtype_coe.ennreal_ofReal).comp R.measurable

theorem biasDomain_measurable (R : Kernel X V) :
    MeasurableSet {x | 0 < firstMoment R x ∧ firstMoment R x < ⊤} :=
  (measurableSet_lt measurable_const (firstMoment_measurable R)).inter
    (measurableSet_lt (firstMoment_measurable R) measurable_const)

/-- The exceptional rows use δ₁, following (sizebias) exactly. -/
def biasMeasure (R : Kernel X V) (x : X) : Measure V :=
  if 0 < firstMoment R x ∧ firstMoment R x < ⊤ then
    (firstMoment R x)⁻¹ • (R x).withDensity (density value)
  else Measure.dirac ⟨1,show (0:ℝ) < 1 from zero_lt_one⟩

theorem biasMeasure_measurable (R : Kernel X V) : Measurable (biasMeasure R) := by
  unfold biasMeasure
  apply Measurable.ite (biasDomain_measurable R) _ measurable_const
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hm : Measurable (density value) := measurable_subtype_coe.ennreal_ofReal
  simp only [smul_apply, smul_eq_mul, withDensity_apply _ hA, ← lintegral_indicator hA]
  exact (firstMoment_measurable R).inv.mul
    ((Measure.measurable_lintegral (hm.indicator hA)).comp R.measurable)

def biasKernel (R : Kernel X V) : Kernel X V :=
  ⟨biasMeasure R, biasMeasure_measurable R⟩

instance biasKernel_isMarkovKernel (R : Kernel X V) : IsMarkovKernel (biasKernel R) := by
  constructor
  intro x
  change IsProbabilityMeasure (biasMeasure R x)
  unfold biasMeasure
  split_ifs with h
  · rw [isProbabilityMeasure_iff, smul_apply, smul_eq_mul,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ENNReal.inv_mul_cancel h.1.ne' h.2.ne
  · infer_instance

theorem biasKernel_on {R : Kernel X V} {x : X}
    (h : 0 < firstMoment R x ∧ firstMoment R x < ⊤)
    {A : Set V} (hA : MeasurableSet A) :
    biasKernel R x A = (∫⁻ v in A, ENNReal.ofReal v.val ∂R x) / firstMoment R x := by
  change biasMeasure R x A = _
  rw [biasMeasure, ite_eq_left h, smul_apply, smul_eq_mul, withDensity_apply _ hA,
    ENNReal.div_eq_inv_mul]
  rfl

theorem biasKernel_off {R : Kernel X V} {x : X}
    (h : ¬ (0 < firstMoment R x ∧ firstMoment R x < ⊤)) :
    biasKernel R x = Measure.dirac ⟨1,show (0:ℝ) < 1 from zero_lt_one⟩ := by
  change biasMeasure R x = _
  exact ite_eq_right h

theorem biasKernel_exact {R : Kernel X V} [IsMarkovKernel R] {x : X}
    (h : 0 < firstMoment R x ∧ firstMoment R x < ⊤) :
    sizeBiased (kernelLaw R x) (kernelLaw (biasKernel R) x) := by
  refine ⟨h,?_⟩
  change (R x).withDensity (density value) = firstMoment R x • biasMeasure R x
  rw [biasMeasure, ite_eq_left h, smul_smul, ENNReal.mul_inv_cancel h.1.ne' h.2.ne, one_smul]

theorem sizeBiased.kernel_eq {R PiLim : Kernel X V} [IsMarkovKernel R] [IsMarkovKernel PiLim] {x : X}
    (h : sizeBiased (kernelLaw R x) (kernelLaw PiLim x)) :
    PiLim x = biasKernel R x := by
  have hm : 0 < firstMoment R x ∧ firstMoment R x < ⊤ := h.1
  have hh : (R x).withDensity (density value) = firstMoment R x • PiLim x := h.2
  change PiLim x = biasMeasure R x
  rw [biasMeasure, ite_eq_left hm, hh, smul_smul, ENNReal.inv_mul_cancel hm.1.ne' hm.2.ne, one_smul]

def kernelTest (R : Kernel X V) (f : V → ℝ) (x : X) : ℝ :=
  ∫ v, f v ∂R x

variable {μ : Measure X} [IsFiniteMeasure μ]
  {Rj : ℕ → Kernel X V} [∀ j, IsMarkovKernel (Rj j)]
  {R PiLim : Kernel X V} [IsMarkovKernel R] [IsMarkovKernel PiLim]

/-- Section 4, including the literal a.e. quantifier over nonnegative
integrable weights and a measure identity valid simultaneously on all
Borel sets. The pair of prescribed kernels alone is conditioned on. -/
theorem kernel_rigidity_4_1
    (hm : ∀ j, ∀ᵐ x ∂μ, 0 < firstMoment (Rj j) x ∧ firstMoment (Rj j) x < ⊤)
    (hr : ∀ f : V → ℝ, Continuous f → (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
      WeakStar μ (fun j => kernelTest (Rj j) f) (kernelTest R f))
    (hp : ∀ f : V → ℝ, Continuous f → (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
      WeakStar μ (fun j => kernelTest (biasKernel (Rj j)) f) (kernelTest PiLim f))
    (hu : ∀ f : V → ℝ, Continuous f → (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
      ∀ ζ : X → ℝ, Integrable ζ μ → (∀ᵐ x ∂μ, 0 ≤ ζ x) →
        limsup (fun j => ∫ x, ζ x * (kernelTest (Rj j) f x *
          kernelTest (biasKernel (Rj j)) f x) ∂μ) atTop ≤
          ∫ x, ζ x * (kernelTest R f x * kernelTest PiLim f x) ∂μ) :
    (∀ᵐ x ∂μ, (0 < firstMoment R x ∧ firstMoment R x < ⊤) ∧
      ∀ A : Set V, MeasurableSet A →
        PiLim x A = (∫⁻ v in A, ENNReal.ofReal v.val ∂R x) / firstMoment R x) ∧
    TendstoInMeasure μ (fun j x => (firstMoment (Rj j) x).toReal) atTop
      (fun x => (firstMoment R x).toReal) := by
  have h : Input41 μ (fun j => kernelLaw (Rj j)) (fun j => kernelLaw (biasKernel (Rj j)))
      (kernelLaw R) (kernelLaw PiLim) := by
    refine ⟨fun _ => kernelLaw_measurable _,fun _ => kernelLaw_measurable _,
      kernelLaw_measurable _, kernelLaw_measurable _,?_,hr,hp,?_⟩
    · exact fun j => (hm j).mono (fun _ hx => biasKernel_exact hx)
    · exact fun f hf hb ζ hi hz => hu f hf hb ζ hi (Eventually.of_forall hz)
  obtain ⟨hs,ht,_⟩ := rigidity_4_1 h
  refine ⟨?_,ht⟩
  filter_upwards [hs] with x hx
  refine ⟨hx.1,?_⟩
  intro A hA
  rw [hx.kernel_eq]
  exact biasKernel_on hx.1 hA

end LSV.Young
