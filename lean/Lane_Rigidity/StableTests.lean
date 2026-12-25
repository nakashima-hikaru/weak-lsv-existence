/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
The auxiliary rigidity argument: transfer of the weak-star tests to individual rows, passage
of the exact continuous constraint, and second moments after collapse.
-/
module

public import Lane_Rigidity.YoungCompactness
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology BoundedContinuousFunction

namespace LSV.Young
variable {X T : Type*} [MeasurableSpace X] [TopologicalSpace T] [MeasurableSpace T]
  {μ : Measure X} [IsFiniteMeasure μ] {Z : ℕ → X → T} {K : Kernel X T} [IsMarkovKernel K]

def WeakStar (μ : Measure X) (f : ℕ → X → ℝ) (g : X → ℝ) : Prop :=
  ∀ u : X → ℝ, Integrable u μ →
    Tendsto (fun j => ∫ x, u x * f j x ∂μ) atTop (𝓝 (∫ x, u x * g x ∂μ))

/-- Eventual upper formulation of (4.1); it is stable under extraction. -/
def WeakUpper (μ : Measure X) (f : ℕ → X → ℝ) (g : X → ℝ) : Prop :=
  ∀ u : X → ℝ, Integrable u μ → (∀ x, 0 ≤ u x) → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ j in atTop, (∫ x, u x * f j x ∂μ) ≤ (∫ x, u x * g x ∂μ) + ε

omit [IsFiniteMeasure μ] in
theorem WeakStar.comp {f : ℕ → X → ℝ} {g : X → ℝ} (h : WeakStar μ f g)
    {s : ℕ → ℕ} (hs : StrictMono s) : WeakStar μ (f ∘ s) g :=
  fun u hu => (h u hu).comp hs.tendsto_atTop

omit [IsFiniteMeasure μ] in
theorem WeakUpper.comp {f : ℕ → X → ℝ} {g : X → ℝ} (h : WeakUpper μ f g)
    {s : ℕ → ℕ} (hs : StrictMono s) : WeakUpper μ (f ∘ s) g :=
  fun u hu hu' ε hε => hs.tendsto_atTop.eventually (h u hu hu' ε hε)

theorem indicator_test (μ : Measure X) (f : X → ℝ) {s : Set X} (hs : MeasurableSet s) :
    (∫ x, s.indicator (fun _ => (1 : ℝ)) x * f x ∂μ) = ∫ x in s, f x ∂μ := by
  rw [← integral_indicator hs]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by by_cases hx : x ∈ s <;> simp [hx]

theorem WeakStar.test_set {f : ℕ → X → ℝ} {g : X → ℝ} (h : WeakStar μ f g)
    {s : Set X} (hs : MeasurableSet s) :
    Tendsto (fun j => ∫ x in s, f j x ∂μ) atTop (𝓝 (∫ x in s, g x ∂μ)) := by
  have hh := h _ ((integrable_const (1:ℝ)).indicator hs)
  simp_rw [indicator_test μ _ hs] at hh
  exact hh

theorem WeakStar.unique {f : ℕ → X → ℝ} {g u : X → ℝ} (h : WeakStar μ f g)
    (h' : WeakStar μ f u) (hg : Integrable g μ) (hu : Integrable u μ) : g =ᵐ[μ] u := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hg.integrableOn)
    (fun _ _ _ => hu.integrableOn)
  intro s hs _
  exact tendsto_nhds_unique (h.test_set hs) (h'.test_set hs)

theorem WeakStar.le {f : ℕ → X → ℝ} {g u : X → ℝ} (h : WeakStar μ f g)
    (h' : WeakUpper μ f u) (hg : Integrable g μ) (hu : Integrable u μ) : g ≤ᵐ[μ] u := by
  apply ae_le_of_forall_setIntegral_le hg hu
  intro s hs _
  apply le_of_forall_pos_le_add
  intro ε hε
  have hh := h' _ ((integrable_const (1:ℝ)).indicator hs)
    (fun x => by by_cases hx : x ∈ s <;> simp [hx]) ε hε
  simp_rw [indicator_test μ _ hs] at hh
  exact le_of_tendsto (h.test_set hs) hh

variable [BorelSpace T] [CompactSpace T]

theorem continuous_int (ν : Measure T) [IsFiniteMeasure ν] {F : T → ℝ} (hF : Continuous F) :
    Integrable F ν :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

theorem continuous_mean_int (K : Kernel X T) [IsMarkovKernel K] (μ : Measure X)
    [IsFiniteMeasure μ] {F : T → ℝ} (hF : Continuous F) :
    Integrable (fun x => ∫ z, F z ∂K x) μ := by
  let u : T →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨F,hF⟩
  apply Integrable.of_bound (hF.measurable.stronglyMeasurable.integral_kernel
    (κ := K)).aestronglyMeasurable ‖u‖
  exact Eventually.of_forall fun x => by
    simpa only [probReal_univ,mul_one] using! (norm_integral_le_of_norm_le_const
      (μ := K x) (Eventually.of_forall u.norm_coe_le_norm))

omit [IsFiniteMeasure μ] [IsMarkovKernel K] [BorelSpace T] in
theorem Stable.test (h : Stable μ Z K) {F : T → ℝ} (hF : Continuous F) :
    WeakStar μ (fun j x => F (Z j x)) (fun x => ∫ z, F z ∂K x) :=
  fun g hg => h g hg (BoundedContinuousFunction.mkOfCompact ⟨F,hF⟩)

/-- The algebraic constraint is a closed condition on the compact triple.
Pass the square of its residual to rule out cancellation. -/
theorem Stable.constraint (h : Stable μ Z K) {F : T → ℝ} (hF : Continuous F)
    (hz : ∀ n, ∀ᵐ x ∂μ, F (Z n x) = 0) :
    ∀ᵐ x ∂μ, ∀ᵐ z ∂K x, F z = 0 := by
  let u := fun z => (F z)^2
  have hu : Continuous u := hF.pow 2
  have hlim := h.test hu (fun _ => 1) (integrable_const _)
  simp only [one_mul] at hlim
  have hz' (n : ℕ) : (∫ x, u (Z n x) ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz n] with x hx
    simp [u,hx]
  simp_rw [hz'] at hlim
  have he : (∫ x, ∫ z, u z ∂K x ∂μ) = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  have hn (ν : Measure T) : 0 ≤ᵐ[ν] u := Eventually.of_forall (fun _ => sq_nonneg _)
  have hm : 0 ≤ᵐ[μ] (fun x => ∫ z, u z ∂K x) :=
    Eventually.of_forall (fun x => integral_nonneg_of_ae (hn (K x)))
  have ha := (integral_eq_zero_iff_of_nonneg_ae hm (continuous_mean_int K μ hu)).mp he
  filter_upwards [ha] with x hx
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (hn (K x)) (continuous_int _ hu)).mp hx]
    with z hzero
  change F z ^ 2 = 0 at hzero
  simpa using hzero

theorem continuous_comp_int (μ : Measure X) [IsFiniteMeasure μ] {F : T → ℝ}
    (hF : Continuous F) {z : X → T} (hz : Measurable z) :
    Integrable (fun x => F (z x)) μ := by
  let u : T →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨F,hF⟩
  exact Integrable.of_bound (hF.measurable.comp hz).aestronglyMeasurable ‖u‖
    (Eventually.of_forall (fun x => u.norm_coe_le_norm (z x)))

omit [IsMarkovKernel K] in
/-- Once K is a Dirac kernel a.e., the second moments converge to zero.
The three tests are 1 against F², F(z) against F, and the target F(z)². -/
theorem Stable.square [SecondCountableTopology T] (h : Stable μ Z K) (hZ : ∀ n, Measurable (Z n))
    {z : X → T} (hz : Measurable z) (he : ∀ᵐ x ∂μ, K x = Measure.dirac (z x))
    {F : T → ℝ} (hF : Continuous F) :
    Tendsto (fun n => ∫ x, (F (Z n x)-F (z x))^2 ∂μ) atTop (𝓝 0) := by
  have hu : Continuous (fun y => F y ^ 2) := hF.pow 2
  have h₁ := h.test hu (fun _ => 1) (integrable_const _)
  simp only [one_mul] at h₁
  have h₂ := h.test hF _ (continuous_comp_int μ hF hz)
  let B := ∫ x, F (z x)^2 ∂μ
  have eq₁ : (∫ x, ∫ y, F y ^ 2 ∂K x ∂μ) = B := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx,integral_dirac' _ _ hu.stronglyMeasurable]
  have eq₂ : (∫ x, F (z x) * (∫ y, F y ∂K x) ∂μ) = B := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx,integral_dirac' _ _ hF.stronglyMeasurable,sq]
  rw [eq₁] at h₁
  rw [eq₂] at h₂
  have h₃ := (h₁.sub (h₂.const_mul 2)).add_const B
  rw [show B - 2*B + B = 0 by ring] at h₃
  apply h₃.congr'
  refine Eventually.of_forall fun n => ?_
  have hi := continuous_comp_int μ hu (hZ n)
  have hj := continuous_comp_int μ hu hz
  have hk := continuous_comp_int μ (F := fun p : T × T => F p.1 * F p.2)
    ((hF.comp continuous_fst).mul (hF.comp continuous_snd)) (hz.prodMk (hZ n))
  change (∫ x, F (Z n x)^2 ∂μ) - 2*(∫ x, F (z x)*F (Z n x) ∂μ) + B = _
  unfold B
  erw [← integral_const_mul, ← integral_sub hi (hk.const_mul 2),
    ← integral_add (hi.sub (hk.const_mul 2)) hj]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => by simp only [Pi.sub_apply]; ring

end LSV.Young
