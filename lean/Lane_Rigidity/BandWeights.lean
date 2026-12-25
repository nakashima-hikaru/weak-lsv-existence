/-
Section 4. The two finite weighted measures on every row, their common
multiplicative ratio, and the estimate on one multiplicative band.
-/
module

public import Lane_Rigidity.BandAlgebra

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Band
open Rigidity
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P Q : Kernel Ω α} [IsMarkovKernel P] [IsMarkovKernel Q]
  {M : Ω → ℝ} {v w : α → ℝ} {s t : Set α}

/-- Conditional version of the hypothesis on Borel tests. -/
def Joint (μ : Measure Ω) (P Q : Kernel Ω α) : Prop :=
  ∀ f : α → ℝ, UnitFn f →
    box μ (fun o => ∫ x, f x ∂P o) (fun o => ∫ x, f x ∂Q o) ≤
      (∫ x, f x ∂(P ∘ₘ μ)) * (∫ x, f x ∂(Q ∘ₘ μ))

structure Setting (μ : Measure Ω) (P Q : Kernel Ω α) (v : α → ℝ) (M : Ω → ℝ) : Prop where
  pos : ∀ x, 0 < v x
  meas : Measurable v
  bias : ExactBias μ P Q v M
  joint : Joint μ P Q

def L (v : α → ℝ) (x : α) := level (v x)
def R (v : α → ℝ) (x : α) := 1 - L v x

omit [IsProbabilityMeasure μ] [IsMarkovKernel P] [IsMarkovKernel Q] in
theorem Setting.left (h : Setting μ P Q v M) : UnitFn (L v) :=
  ⟨h.meas.div (measurable_const.add h.meas),
    fun x => ⟨(level_mem (h.pos x)).1.le,(level_mem (h.pos x)).2.le⟩⟩

omit [IsProbabilityMeasure μ] [IsMarkovKernel P] [IsMarkovKernel Q] in
theorem Setting.right (h : Setting μ P Q v M) : UnitFn (R v) :=
  ⟨measurable_const.sub h.left.meas,
    fun x => ⟨sub_nonneg.mpr (h.left.le x),sub_le_self _ (h.left.nn x)⟩⟩

omit [IsProbabilityMeasure μ] [IsMarkovKernel P] [IsMarkovKernel Q] in
theorem Setting.id (h : Setting μ P Q v M) (x : α) : L v x = v x * R v x :=
  (div_eq_iff (sub_pos.mpr (level_mem (h.pos x)).2).ne').mp (level_inverse (h.pos x))

def mass (w : α → ℝ) (p : Measure α) (s : Set α) : ℝ := ∫ x in s, w x ∂p

def cells (w : α → ℝ) (P : Kernel Ω α) (s : Set α) (o : Ω) := mass w (P o) s

theorem UnitFn.mass_bounds (hw : UnitFn w) (p : Measure α) [IsProbabilityMeasure p]
    (hs : MeasurableSet s) : 0 ≤ mass w p s ∧ mass w p s ≤ 1 := by
  simpa only [mass,integral_indicator hs] using (hw.indicator hs).expect p

theorem UnitFn.cells (hw : UnitFn w) (P : Kernel Ω α) [IsMarkovKernel P]
    (hs : MeasurableSet s) : UnitFn (cells w P s) := by
  refine ⟨?_,fun o => hw.mass_bounds (P o) hs⟩
  have he : Measurable (fun o => ∫ x, s.indicator w x ∂P o) :=
    ((hw.meas.indicator hs).stronglyMeasurable.integral_kernel (κ := P)).measurable
  simp only [integral_indicator hs] at he
  exact he

theorem UnitFn.mass_union (hw : UnitFn w) (p : Measure α) [IsProbabilityMeasure p]
    (ht : MeasurableSet t) (hst : Disjoint s t) :
    mass w p (s ∪ t) = mass w p s + mass w p t :=
  setIntegral_union hst ht (hw.integrable p).integrableOn (hw.integrable p).integrableOn

theorem UnitFn.cells_union (hw : UnitFn w) (P : Kernel Ω α) [IsMarkovKernel P]
    (ht : MeasurableSet t) (hst : Disjoint s t) :
    Band.cells w P (s ∪ t) = Band.cells w P s + Band.cells w P t :=
  funext fun o => hw.mass_union (P o) ht hst

omit [IsProbabilityMeasure μ] [IsMarkovKernel P] [IsMarkovKernel Q] in
theorem Setting.relation (h : Setting μ P Q v M) (hs : MeasurableSet s) :
    ∀ᵐ o ∂μ, 0 < M o ∧ cells (L v) P s o = M o * cells (R v) Q s o := by
  filter_upwards [h.bias] with o ho
  refine ⟨ho.1,?_⟩
  let f := fun x => s.indicator (R v) x
  have hfm : Measurable (density v) := h.meas.ennreal_ofReal
  have hft : ∀ᵐ x ∂P o, density v x < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he := integral_withDensity_eq_integral_toReal_smul hfm hft f
  rw [ho.2, integral_smul_measure, ENNReal.toReal_ofReal ho.1.le,smul_eq_mul] at he
  have hh (x : α) : (density v x).toReal • f x = s.indicator (L v) x := by
    by_cases hx : x ∈ s
    · simp only [f,indicator_of_mem hx,density,ENNReal.toReal_ofReal (h.pos x).le,smul_eq_mul]
      exact (h.id x).symm
    · simp [f,hx]
  simp_rw [hh] at he
  unfold f at he
  simp only [integral_indicator hs] at he
  exact he.symm

def Bound (μ : Measure Ω) (P Q : Kernel Ω α) (v : α → ℝ) (k : ℝ) (s : Set α) : Prop :=
  box μ (cells (L v) P s) (cells (R v) Q s) ≤
    k * mass (L v) (P ∘ₘ μ) s * mass (R v) (Q ∘ₘ μ) s

omit [IsProbabilityMeasure μ] [IsMarkovKernel P] [IsMarkovKernel Q] in
theorem Setting.same_test (h : Setting μ P Q v M) (hs : MeasurableSet s) :
    box μ (cells (L v) P s) (cells (L v) Q s) ≤
    mass (L v) (P ∘ₘ μ) s * mass (L v) (Q ∘ₘ μ) s := by
  have he := h.joint _ (h.left.indicator hs)
  simp only [integral_indicator hs] at he
  exact he

theorem Setting.band (h : Setting μ P Q v M) (hs : MeasurableSet s)
    {l k : ℝ} (hl : 0 < l)
    (hsup : ∀ x ∈ s, l ≤ v x ∧ v x ≤ k*l) :
    Bound μ P Q v k s := by
  have hlo (p : Measure α) [IsProbabilityMeasure p] :
      l * mass (R v) p s ≤ mass (L v) p s := by
    rw [mass,mass,← integral_const_mul]
    apply integral_mono_ae ((h.right.integrable p).integrableOn.const_mul l)
      (h.left.integrable p).integrableOn
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [h.id x]
    exact mul_le_mul_of_nonneg_right (hsup x hx).1 (h.right.nn x)
  have hhi (p : Measure α) [IsProbabilityMeasure p] :
      mass (L v) p s ≤ (k*l) * mass (R v) p s := by
    rw [mass,mass,← integral_const_mul]
    apply integral_mono_ae (h.left.integrable p).integrableOn
      ((h.right.integrable p).integrableOn.const_mul (k*l))
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [h.id x]
    exact mul_le_mul_of_nonneg_right (hsup x hx).2 (h.right.nn x)
  unfold Bound
  apply le_of_mul_le_mul_left _ hl
  calc
    _ ≤ box μ (cells (L v) P s) (cells (L v) Q s) := by
      unfold box
      rw [← integral_const_mul]
      apply integral_mono
        (((h.left.cells P hs).mul (h.right.cells Q hs)).integrable μ |>.const_mul l)
        (((h.left.cells P hs).mul (h.left.cells Q hs)).integrable μ)
      intro o
      change l * (_ * _) ≤ _ * _
      rw [mul_left_comm l]
      exact mul_le_mul_of_nonneg_left (hlo (Q o)) ((h.left.cells P hs).nn o)
    _ ≤ _ := h.same_test hs
    _ ≤ _ := by
      have he := mul_le_mul_of_nonneg_left (hhi (Q ∘ₘ μ)) (h.left.mass_bounds (P ∘ₘ μ) hs).1
      linarith only [he]

end LSV.Band
