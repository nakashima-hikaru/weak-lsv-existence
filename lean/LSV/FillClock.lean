module

public import LSV.ArrowMartingale

@[expose] public section

/-!
# Independent continuous martingale on a random clock

A chain's clock is allowed to start, stop, and restart. Conditional on
the chain path the additional term is Brownian motion sampled at this
clock. This realizes the law of the independent Brownian integral on
the low-variance set without any continuity of the variance.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal
namespace LSV.Fill
variable {T Ω Z : Type*} [Preorder T] [m : MeasurableSpace Ω] [m' : MeasurableSpace Z]

structure Clock (ℱ : Filtration T m) where
  C : T → Ω → ℝ≥0
  past : ∀ t, Measurable[ℱ t] (C t)
  mono : ∀ ω, Monotone fun t ↦ C t ω
  bounded : ∀ t, ∃ b : ℝ, ∀ ω, (C t ω : ℝ) ≤ b

variable {ℱ : Filtration T m} (D : Clock ℱ) (𝒢 : Filtration ℝ≥0 m')

/-- It suffices that fixing either coordinate leaves an adapted test on
the other one, with the appropriate conditional time. The ambient
measurability constraint is essential for Fubini. -/
@[instance_reducible] def info (t : T) : MeasurableSpace (Ω × Z) where
  MeasurableSet' A := MeasurableSet A ∧
    (∀ z : Z, MeasurableSet[ℱ t] {ω | (ω,z) ∈ A}) ∧
    (∀ ω : Ω, MeasurableSet[𝒢 (D.C t ω)] {z | (ω,z) ∈ A})
  measurableSet_empty := ⟨MeasurableSet.empty,fun _ ↦ @MeasurableSet.empty Ω (ℱ t),
    fun ω ↦ @MeasurableSet.empty Z (𝒢 (D.C t ω))⟩
  measurableSet_compl := fun A h ↦
    ⟨h.1.compl,fun z ↦ (h.2.1 z).compl,fun ω ↦ (h.2.2 ω).compl⟩
  measurableSet_iUnion := by
    intro A h
    refine ⟨MeasurableSet.iUnion fun n ↦ (h n).1, ?_, ?_⟩
    · intro z
      simp only [mem_iUnion,ofPred_exists]
      exact MeasurableSet.iUnion fun n ↦ (h n).2.1 z
    · intro ω
      simp only [mem_iUnion,ofPred_exists]
      exact MeasurableSet.iUnion fun n ↦ (h n).2.2 ω

def joined : Filtration T (inferInstance : MeasurableSpace (Ω × Z)) where
  seq := info D 𝒢
  mono' := fun _ _ h _ ha ↦ ⟨ha.1,fun z ↦ ℱ.mono h _ (ha.2.1 z),
    fun ω ↦ 𝒢.mono (D.mono ω h) _ (ha.2.2 ω)⟩
  le' := fun _ _ h ↦ h.1

theorem first_visible (t : T) :
    @Measurable (Ω × Z) Ω (joined D 𝒢 t) (ℱ t) Prod.fst := by
  intro A hA
  refine ⟨measurable_fst (ℱ.le _ A hA),fun _ ↦ hA,?_⟩
  intro ω
  by_cases h : ω ∈ A <;> simp [h]

def noise (W : ℝ≥0 → Z → ℝ) (t : T) (x : Ω × Z) := W (D.C t x.1) x.2

theorem noise_visible {W : ℝ≥0 → Z → ℝ} (hm : Measurable (Function.uncurry W))
    (hW : ∀ t, Measurable[𝒢 t] (W t)) (t : T) :
    Measurable[joined D 𝒢 t] (noise D W t) := by
  intro A hA
  refine ⟨(hm.comp (((D.past t).mono (ℱ.le _) le_rfl).comp measurable_fst
    |>.prodMk measurable_snd)) hA, ?_, fun ω ↦ hW _ hA⟩
  intro z
  exact (hm.comp ((D.past t).prodMk (measurable_const (a:=z)))) hA

end LSV.Fill
