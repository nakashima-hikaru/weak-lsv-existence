/-
Theorem 4.1. The joint limit only has to separate subsets of
the space of the prescribed pair. A single null set on this space
suffices for all the continuous tests and all the balance identities.
-/
module

public import Lane_Rigidity.PairExtraction
public import Lane_Rigidity.DenseRows

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal ProbabilityTheory Topology BoundedContinuousFunction

namespace LSV.Young
section Across
variable {X Y T : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] [CompactSpace T]
  {μ : Measure X} [IsFiniteMeasure μ] {B : X → Y} {Z : ℕ → X → T}
  {K : Kernel Y T} [IsMarkovKernel K] {F : T → ℝ} {G : Y → ℝ}

omit [BorelSpace T] [IsFiniteMeasure μ] [IsMarkovKernel K] in
theorem Across.test (h : Across μ B Z K) (hF : Continuous F)
    (g : Y → ℝ) (hg : Integrable g (μ.map B)) :
    Tendsto (fun j => ∫ x, g (B x) * F (Z j x) ∂μ) atTop
      (𝓝 (∫ y, g y * (∫ z, F z ∂K y) ∂μ.map B)) :=
  h g hg (BoundedContinuousFunction.mkOfCompact ⟨F,hF⟩)

theorem Across.unique (h : Across μ B Z K) (hB : Measurable B) (hF : Continuous F)
    (hG : Measurable G) (hi : Integrable G (μ.map B))
    (h' : WeakStar μ (fun j x => F (Z j x)) (fun x => G (B x))) :
    (fun y => ∫ z, F z ∂K y) =ᵐ[μ.map B] G := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => (continuous_mean_int K (μ.map B) hF).integrableOn)
    (fun _ _ _ => hi.integrableOn)
  intro s hs _
  let w := s.indicator (fun _ => (1:ℝ))
  have hw : Integrable w (μ.map B) := (integrable_const _).indicator hs
  have hwm : Measurable w := measurable_const.indicator hs
  have he := tendsto_nhds_unique (h.test hF w hw) (h' (w ∘ B) (hw.comp_measurable hB))
  change (∫ y, w y * (∫ z, F z ∂K y) ∂μ.map B) = ∫ x, w (B x) * G (B x) ∂μ at he
  rw [← integral_map (f := fun y => w y * G y) hB.aemeasurable (hwm.mul hG).aestronglyMeasurable] at he
  simpa only [w,indicator_test _ _ hs] using he

theorem Across.le (h : Across μ B Z K) (hB : Measurable B) (hF : Continuous F)
    (hG : Measurable G) (hi : Integrable G (μ.map B))
    (h' : WeakUpper μ (fun j x => F (Z j x)) (fun x => G (B x))) :
    (fun y => ∫ z, F z ∂K y) ≤ᵐ[μ.map B] G := by
  apply ae_le_of_forall_setIntegral_le (continuous_mean_int K (μ.map B) hF) hi
  intro s hs _
  let w := s.indicator (fun _ => (1:ℝ))
  have hw : Integrable w (μ.map B) := (integrable_const _).indicator hs
  have hwm : Measurable w := measurable_const.indicator hs
  have hw0 : ∀ x, 0 ≤ (w ∘ B) x := by
    intro x
    by_cases hx : B x ∈ s <;> simp [w,hx]
  have he : (∫ y, w y * (∫ z, F z ∂K y) ∂μ.map B) ≤ ∫ y, w y * G y ∂μ.map B := by
    rw [integral_map (f := fun y => w y * G y) hB.aemeasurable (hwm.mul hG).aestronglyMeasurable]
    apply le_of_forall_pos_le_add
    intro ε hε
    exact le_of_tendsto (h.test hF w hw) (h' (w ∘ B) (hw.comp_measurable hB) hw0 ε hε)
  simpa only [w,indicator_test _ _ hs] using he

/-- Square the continuous residual before taking expectations; a signed
residual of mean zero alone would not imply the rowwise identity. -/
theorem Across.constraint (h : Across μ B Z K) (hF : Continuous F)
    (hz : ∀ n, ∀ᵐ x ∂μ, F (Z n x) = 0) :
    ∀ᵐ y ∂μ.map B, ∀ᵐ z ∂K y, F z = 0 := by
  let u := fun z => (F z)^2
  have hu : Continuous u := hF.pow 2
  have hlim := h.test hu (fun _ => 1) (integrable_const _)
  simp only [one_mul] at hlim
  have hz' (n : ℕ) : (∫ x, u (Z n x) ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz n] with x hx
    simp [u,hx]
  simp_rw [hz'] at hlim
  have he : (∫ y, ∫ z, u z ∂K y ∂μ.map B) = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  have hn (ν : Measure T) : 0 ≤ᵐ[ν] u := Eventually.of_forall (fun _ => sq_nonneg _)
  have hm : 0 ≤ᵐ[μ.map B] (fun y => ∫ z, u z ∂K y) :=
    Eventually.of_forall (fun y => integral_nonneg_of_ae (hn (K y)))
  have ha := (integral_eq_zero_iff_of_nonneg_ae hm (continuous_mean_int K (μ.map B) hu)).mp he
  filter_upwards [ha] with y hy
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (hn (K y)) (continuous_int _ hu)).mp hy]
    with z hzero
  change F z ^ 2 = 0 at hzero
  simpa using hzero
end Across

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  [CompactSpace A] [PolishSpace A]
  {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {Z : ℕ → X → Triple A} {K : Kernel (ProbabilityMeasure A × ProbabilityMeasure A) (Triple A)}
  [IsMarkovKernel K] {r q : X → ProbabilityMeasure A} {a : C(A,ℝ)}

local instance : BorelSpace (ProbabilityMeasure A) := law_borel
local instance : PolishSpace (ProbabilityMeasure A) := law_polish
local instance : Nonempty (UnitTest A) := ⟨⟨0, fun _ => ⟨le_rfl,zero_le_one⟩⟩⟩

set_option maxHeartbeats 960000 in
theorem OneSided.pair_rows (h : OneSided μ Z r q a) (hr : Measurable r) (hq : Measurable q)
    (hs : Across μ (fun x => (r x,q x)) Z K) :
    ∀ᵐ y ∂μ.map (fun x => (r x,q x)), Row (K y) y.1 y.2 a := by
  let B := fun x => (r x,q x)
  have hB : Measurable B := hr.prodMk hq
  have hp : ∀ᵐ y ∂μ.map B, ∀ f : UnitTest A, (∫ z, obsP f.val z ∂K y) = eval f.val y.1 := by
    apply simultaneously
    · intro y
      exact isClosed_eq ((integral_continuous_test (K y)).comp
        (obsP_continuous.comp continuous_subtype_val))
        ((integral_continuous_test (y.1 : Measure A)).comp continuous_subtype_val)
    · intro f
      have hc : Continuous (fun y : ProbabilityMeasure A × ProbabilityMeasure A =>
        eval f.val y.1) := (eval_continuous f.val).comp continuous_fst
      exact hs.unique hB (obsP f.val).continuous hc.measurable
        (continuous_int _ hc) (h.left f)
  have hp' : ∀ᵐ y ∂μ.map B, ∀ f : UnitTest A, (∫ z, obsQ f.val z ∂K y) = eval f.val y.2 := by
    apply simultaneously
    · intro y
      exact isClosed_eq ((integral_continuous_test (K y)).comp
        (obsQ_continuous.comp continuous_subtype_val))
        ((integral_continuous_test (y.2 : Measure A)).comp continuous_subtype_val)
    · intro f
      have hc : Continuous (fun y : ProbabilityMeasure A × ProbabilityMeasure A =>
        eval f.val y.2) := (eval_continuous f.val).comp continuous_snd
      exact hs.unique hB (obsQ f.val).continuous hc.measurable
        (continuous_int _ hc) (h.right f)
  have hj : ∀ᵐ y ∂μ.map B, ∀ f : UnitTest A,
      (∫ z, obsPQ f.val z ∂K y) ≤ eval f.val y.1 * eval f.val y.2 := by
    apply simultaneously
    · intro y
      exact isClosed_le ((integral_continuous_test (K y)).comp
        (obsPQ_continuous.comp continuous_subtype_val))
        (((integral_continuous_test (y.1 : Measure A)).comp continuous_subtype_val).mul
          ((integral_continuous_test (y.2 : Measure A)).comp continuous_subtype_val))
    · intro f
      have he := eval_continuous f.val
      have hc : Continuous (fun y : ProbabilityMeasure A × ProbabilityMeasure A =>
        eval f.val y.1 * eval f.val y.2) :=
        ((he.comp continuous_fst).mul (he.comp continuous_snd))
      exact hs.le hB (obsPQ f.val).continuous hc.measurable (continuous_int _ hc) (h.joint f)
  have hz : ∀ᵐ y ∂μ.map B, ∀ᵐ z ∂K y, ∀ f : C(A,ℝ), residual a f z = 0 := by
    apply simultaneously_kernel
    · exact fun z => isClosed_eq (residual_test_continuous a z) continuous_const
    · exact fun f => hs.constraint (residual_row_continuous a f) (h.exactRow f)
  filter_upwards [hp,hp',hj,hz] with x hx hx' hxy hxz
  exact ⟨hx,hx',hxy,hxz⟩

end LSV.Young
