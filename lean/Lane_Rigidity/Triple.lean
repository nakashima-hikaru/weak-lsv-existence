/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
The auxiliary rigidity argument: the compact state and countable test classes. The map
f ↦ (p ↦ p(f)) is contractive in the uniform norm, so a single
countable family suffices, even inside the quadratic inequality.
-/
module

public import Lane_Rigidity.LawBorel
public import Lane_Rigidity.StableTests
public import Lane_Rigidity.LevelRecovery
public import Mathlib.Topology.ContinuousMap.Algebra

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Young

abbrev I := Set.Icc (0 : ℝ) 1
abbrev Triple (A : Type*) [MeasurableSpace A] :=
  ProbabilityMeasure A × ProbabilityMeasure A × I

section Kernel
variable {A : Type*} [MeasurableSpace A]

def P : Kernel (Triple A) A :=
  ⟨fun z => z.1.toMeasure, measurable_subtype_coe.comp measurable_fst⟩

def Q : Kernel (Triple A) A :=
  ⟨fun z => z.2.1.toMeasure, measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)⟩

instance : IsMarkovKernel (P (A := A)) :=
  ⟨fun z => (inferInstance : IsProbabilityMeasure z.1.toMeasure)⟩
instance : IsMarkovKernel (Q (A := A)) :=
  ⟨fun z => (inferInstance : IsProbabilityMeasure z.2.1.toMeasure)⟩

def theta (z : Triple A) : ℝ := z.2.2
def meanLevel (z : Triple A) : ℝ := theta z / (1-theta z)

end Kernel

section Dense
variable {X D : Type*} [MeasurableSpace X] [TopologicalSpace D]
  [SeparableSpace D] [Nonempty D] {μ : Measure X}

theorem simultaneously {p : X → D → Prop} (hclosed : ∀ x, IsClosed {d | p x d})
    (h : ∀ d, ∀ᵐ x ∂μ, p x d) : ∀ᵐ x ∂μ, ∀ d, p x d := by
  filter_upwards [ae_all_iff.mpr (fun n => h (denseSeq D n))] with x hx
  exact fun d => (denseRange_denseSeq D).induction_on d (hclosed x) hx

theorem simultaneously_kernel {T : Type*} [MeasurableSpace T] {K : Kernel X T}
    {p : T → D → Prop} (hclosed : ∀ z, IsClosed {d | p z d})
    (h : ∀ d, ∀ᵐ x ∂μ, ∀ᵐ z ∂K x, p z d) :
    ∀ᵐ x ∂μ, ∀ᵐ z ∂K x, ∀ d, p z d := by
  filter_upwards [ae_all_iff.mpr (fun n => h (denseSeq D n))] with x hx
  filter_upwards [ae_all_iff.mpr hx] with z hz
  exact fun d => (denseRange_denseSeq D).induction_on d (hclosed z) hz
end Dense

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  [CompactSpace A] [PolishSpace A]

local instance : BorelSpace (ProbabilityMeasure A) := law_borel
local instance : PolishSpace (ProbabilityMeasure A) := law_polish

abbrev UnitTest (A : Type*) [TopologicalSpace A] :=
  {f : C(A,ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1}

/-- Mean of a continuous test at a probability law, continuous in both
the test (uniform norm) and the law (weak topology). -/
def eval (f : C(A,ℝ)) (p : ProbabilityMeasure A) : ℝ :=
  ∫ y, f y ∂(p : Measure A)

omit [PolishSpace A] in
theorem eval_continuous (f : C(A,ℝ)) :
    Continuous (eval f) := ProbabilityMeasure.continuous_integral_continuousMap f

omit [PolishSpace A] in
theorem eval_contraction (p : ProbabilityMeasure A) (f g : C(A,ℝ)) :
    dist (eval f p) (eval g p) ≤ dist f g := by
  unfold eval
  rw [dist_eq_norm,dist_eq_norm, ← integral_sub
    (continuous_int _ f.continuous) (continuous_int _ g.continuous)]
  simpa only [probReal_univ,mul_one] using! norm_integral_le_of_norm_le_const
    (μ := (p : Measure A)) (Eventually.of_forall (f-g).norm_coe_le_norm)

omit [PolishSpace A] in
theorem eval_unit {f : C(A,ℝ)} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (p : ProbabilityMeasure A) : 0 ≤ eval f p ∧ eval f p ≤ 1 := by
  refine ⟨integral_nonneg (fun x => (hf x).1),?_⟩
  have h := integral_mono (continuous_int (p : Measure A) f.continuous)
    (integrable_const (1:ℝ)) (fun x => (hf x).2)
  simpa [eval] using h

def observe {T : Type*} [TopologicalSpace T] (p : C(T,ProbabilityMeasure A)) (f : C(A,ℝ)) :
    C(T,ℝ) := ⟨fun z => eval f (p z),(eval_continuous f).comp p.continuous⟩

omit [PolishSpace A] in
theorem observe_continuous {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (p : C(T,ProbabilityMeasure A)) : Continuous (observe p) := by
  apply Metric.continuous_iff.mpr
  intro f ε hε
  refine ⟨ε,hε,fun g hg => lt_of_le_of_lt ?_ hg⟩
  exact (ContinuousMap.dist_le dist_nonneg).mpr fun z => eval_contraction (p z) g f

def firstLaw : C(Triple A,ProbabilityMeasure A) := ⟨Prod.fst,continuous_fst⟩
def secondLaw : C(Triple A,ProbabilityMeasure A) := ⟨fun z => z.2.1,continuous_fst.comp continuous_snd⟩

def obsP (f : C(A,ℝ)) : C(Triple A,ℝ) := observe firstLaw f
def obsQ (f : C(A,ℝ)) : C(Triple A,ℝ) := observe secondLaw f
def obsPQ (f : C(A,ℝ)) : C(Triple A,ℝ) := obsP f * obsQ f

theorem obsP_continuous : Continuous (obsP (A := A)) := observe_continuous firstLaw
theorem obsQ_continuous : Continuous (obsQ (A := A)) := observe_continuous secondLaw
theorem obsPQ_continuous : Continuous (obsPQ (A := A)) :=
  obsP_continuous.mul obsQ_continuous

def residual (a : C(A,ℝ)) (f : C(A,ℝ)) (z : Triple A) :=
  (1-theta z) * obsP (a*f) z - theta z * obsQ ((1-a)*f) z

omit [PolishSpace A] in
theorem residual_row_continuous (a f : C(A,ℝ)) : Continuous (residual a f) := by
  have ht : Continuous (theta (A := A)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact ((continuous_const.sub ht).mul (obsP (a*f)).continuous).sub
    (ht.mul (obsQ ((1-a)*f)).continuous)

theorem residual_test_continuous (a : C(A,ℝ)) (z : Triple A) :
    Continuous (fun f => residual a f z) := by
  have hp : Continuous (fun f : C(A,ℝ) => obsP (a*f) z) :=
    (integral_continuous_test (P z)).comp (continuous_const.mul continuous_id)
  have hq : Continuous (fun f : C(A,ℝ) => obsQ ((1-a)*f) z) :=
    (integral_continuous_test (Q z)).comp (continuous_const.mul continuous_id)
  exact (continuous_const.mul hp).sub (continuous_const.mul hq)

end LSV.Young
