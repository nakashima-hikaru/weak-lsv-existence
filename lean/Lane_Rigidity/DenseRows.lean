/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
The auxiliary rigidity argument. Simultaneous rowwise passage of all continuous tests
through the Young limit. There is just one null set in the base.
-/
module

public import Lane_Rigidity.Triple

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Young
variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  [CompactSpace A] [PolishSpace A]
  {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {Z : ℕ → X → Triple A} {K : Kernel X (Triple A)} [IsMarkovKernel K]
  {r q : X → ProbabilityMeasure A} {a : C(A,ℝ)}

local instance : BorelSpace (ProbabilityMeasure A) := law_borel
local instance : PolishSpace (ProbabilityMeasure A) := law_polish
local instance : Nonempty (UnitTest A) := ⟨⟨0, fun _ => ⟨le_rfl,zero_le_one⟩⟩⟩

/-- (4.1) after compactification; the residual is the exact size-bias
constraint before extracting a subsequence. -/
structure OneSided (μ : Measure X) (Z : ℕ → X → Triple A)
    (r q : X → ProbabilityMeasure A) (a : C(A,ℝ)) : Prop where
  left : ∀ f : UnitTest A, WeakStar μ (fun j x => obsP f.1 (Z j x)) (fun x => eval f.1 (r x))
  right : ∀ f : UnitTest A, WeakStar μ (fun j x => obsQ f.1 (Z j x)) (fun x => eval f.1 (q x))
  joint : ∀ f : UnitTest A, WeakUpper μ (fun j x => obsPQ f.1 (Z j x))
    (fun x => eval f.1 (r x) * eval f.1 (q x))
  exactRow : ∀ f : C(A,ℝ), ∀ j, ∀ᵐ x ∂μ, residual a f (Z j x) = 0

omit [PolishSpace A] [IsFiniteMeasure μ] in
theorem OneSided.comp (h : OneSided μ Z r q a) {s : ℕ → ℕ} (hs : StrictMono s) :
    OneSided μ (Z ∘ s) r q a :=
  ⟨fun f => (h.left f).comp hs,fun f => (h.right f).comp hs,
    fun f => (h.joint f).comp hs,fun f j => h.exactRow f (s j)⟩

structure Row (ν : Measure (Triple A)) (r q : ProbabilityMeasure A) (a : C(A,ℝ)) : Prop where
  left : ∀ f : UnitTest A, (∫ z, obsP f.1 z ∂ν) = eval f.1 r
  right : ∀ f : UnitTest A, (∫ z, obsQ f.1 z ∂ν) = eval f.1 q
  joint : ∀ f : UnitTest A, (∫ z, obsPQ f.1 z ∂ν) ≤ eval f.1 r * eval f.1 q
  exactRow : ∀ᵐ z ∂ν, ∀ f : C(A,ℝ), residual a f z = 0

set_option maxHeartbeats 960000 in
theorem OneSided.rows (h : OneSided μ Z r q a) (hr : Measurable r) (hq : Measurable q)
    (hs : Stable μ Z K) : ∀ᵐ x ∂μ, Row (K x) (r x) (q x) a := by
  have hp : ∀ᵐ x ∂μ, ∀ f : UnitTest A, (∫ z, obsP f.val z ∂K x) = eval f.val (r x) := by
    apply simultaneously
    · intro x
      exact isClosed_eq ((integral_continuous_test (K x)).comp
        (obsP_continuous.comp continuous_subtype_val))
        ((integral_continuous_test (r x : Measure A)).comp continuous_subtype_val)
    · intro f
      exact (hs.test (obsP f.val).continuous).unique (h.left f)
        (continuous_mean_int K μ (obsP f.val).continuous)
        (continuous_comp_int μ (eval_continuous f.val) hr)
  have hp' : ∀ᵐ x ∂μ, ∀ f : UnitTest A, (∫ z, obsQ f.val z ∂K x) = eval f.val (q x) := by
    apply simultaneously
    · intro x
      exact isClosed_eq ((integral_continuous_test (K x)).comp
        (obsQ_continuous.comp continuous_subtype_val))
        ((integral_continuous_test (q x : Measure A)).comp continuous_subtype_val)
    · intro f
      exact (hs.test (obsQ f.val).continuous).unique (h.right f)
        (continuous_mean_int K μ (obsQ f.val).continuous)
        (continuous_comp_int μ (eval_continuous f.val) hq)
  have hj : ∀ᵐ x ∂μ, ∀ f : UnitTest A,
      (∫ z, obsPQ f.val z ∂K x) ≤ eval f.val (r x) * eval f.val (q x) := by
    apply simultaneously
    · intro x
      exact isClosed_le ((integral_continuous_test (K x)).comp
        (obsPQ_continuous.comp continuous_subtype_val))
        (((integral_continuous_test (r x : Measure A)).comp continuous_subtype_val).mul
          ((integral_continuous_test (q x : Measure A)).comp continuous_subtype_val))
    · intro f
      have he := eval_continuous f.val
      exact (hs.test (obsPQ f.val).continuous).le (h.joint f)
        (continuous_mean_int K μ (obsPQ f.val).continuous)
        (continuous_comp_int μ (F := fun t : ProbabilityMeasure A × ProbabilityMeasure A =>
          eval f.val t.1 * eval f.val t.2)
          ((he.comp continuous_fst).mul (he.comp continuous_snd)) (hr.prodMk hq))
  have hz : ∀ᵐ x ∂μ, ∀ᵐ z ∂K x, ∀ f : C(A,ℝ), residual a f z = 0 := by
    apply simultaneously_kernel
    · exact fun z => isClosed_eq (residual_test_continuous a z) continuous_const
    · exact fun f => hs.constraint (residual_row_continuous a f) (h.exactRow f)
  filter_upwards [hp,hp',hj,hz] with x hx hx' hxy hxz
  exact ⟨hx,hx',hxy,hxz⟩

end LSV.Young
