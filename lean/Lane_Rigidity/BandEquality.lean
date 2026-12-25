/-
Section 4, (Clower) and the equality chain. All normalization is by
strictly positive total masses, not by the mass of the test set.
-/
module

public import Lane_Rigidity.BandSum

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Band
open Rigidity
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P Q : Kernel Ω α} [IsMarkovKernel P] [IsMarkovKernel Q]
  {M : Ω → ℝ} {v w : α → ℝ} {s : Set α}

theorem UnitFn.mass_compl (hw : UnitFn w) (p : Measure α) [IsProbabilityMeasure p]
    (hs : MeasurableSet s) :
    mass w p sᶜ = mass w p univ - mass w p s := by
  simp only [mass,Measure.restrict_univ,setIntegral_compl hs (hw.integrable p)]

theorem UnitFn.cells_compl (hw : UnitFn w) (P : Kernel Ω α) [IsMarkovKernel P]
    (hs : MeasurableSet s) :
    Band.cells w P sᶜ = Band.cells w P univ - Band.cells w P s :=
  funext fun o => hw.mass_compl (P o) hs

theorem UnitFn.mass_le (hw : UnitFn w) (p : Measure α) [IsProbabilityMeasure p]
    (hs : MeasurableSet s) : mass w p s ≤ mass w p univ := by
  have hi := (hw.mass_bounds p hs.compl).1
  rw [hw.mass_compl p hs] at hi
  exact sub_nonneg.mp hi

theorem UnitFn.mass_pos (hw : UnitFn w) (hw' : ∀ x, 0 < w x)
    (p : Measure α) [IsProbabilityMeasure p] : 0 < mass w p univ := by
  rw [mass,Measure.restrict_univ]
  exact positive_integral p (hw.integrable p) (Eventually.of_forall hw')

theorem UnitFn.mean (hw : UnitFn w) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Kernel Ω α) [IsMarkovKernel P] (hs : MeasurableSet s) :
    (∫ o, Band.cells w P s o ∂μ) = mass w (P ∘ₘ μ) s := by
  have he := (mean_integral (P := P) (μ := μ)
    ((hw.indicator hs).integrable (P ∘ₘ μ))).2.symm
  simp only [integral_indicator hs] at he
  exact he

omit [IsProbabilityMeasure μ] [IsMarkovKernel P] [IsMarkovKernel Q] in
theorem Setting.Lpos (h : Setting μ P Q v M) (x : α) : 0 < L v x :=
  (level_mem (h.pos x)).1

omit [IsProbabilityMeasure μ] [IsMarkovKernel P] [IsMarkovKernel Q] in
theorem Setting.Rpos (h : Setting μ P Q v M) (x : α) : 0 < R v x :=
  sub_pos.mpr (level_mem (h.pos x)).2

omit [IsProbabilityMeasure μ] [IsMarkovKernel P] [IsMarkovKernel Q] in
theorem Setting.total (h : Setting μ P Q v M)
    (p : Measure α) [IsProbabilityMeasure p] :
    mass (R v) p univ = 1 - mass (L v) p univ := by
  simp only [mass,Measure.restrict_univ,R]
  rw [integral_sub (integrable_const _) (h.left.integrable p)]
  simp

theorem Setting.lower (h : Setting μ P Q v M) :
    mass (L v) (P ∘ₘ μ) univ * mass (R v) (Q ∘ₘ μ) univ ≤
      box μ (cells (L v) P univ) (cells (R v) Q univ) := by
  have hi := h.left.cells P MeasurableSet.univ
  have hj := h.left.cells Q MeasurableSet.univ
  have he : box μ (cells (L v) P univ) (cells (R v) Q univ) =
      mass (L v) (P ∘ₘ μ) univ - box μ (cells (L v) P univ) (cells (L v) Q univ) := by
    rw [← h.left.mean μ P MeasurableSet.univ,box,box,
      ← integral_sub (hi.integrable μ) ((hi.mul hj).integrable μ)]
    apply integral_congr_ae
    refine Eventually.of_forall fun o => ?_
    simp only [cells,h.total (Q o)]
    ring
  rw [he,h.total (Q ∘ₘ μ)]
  linarith only [h.same_test MeasurableSet.univ]

/-- (Cupper) on A and its complement, and (Clower) on the whole space.
The quadratic identity proves both normalized equalities at once. -/
theorem Setting.proportional (h : Setting μ P Q v M) (hs : MeasurableSet s) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      mass (L v) (P ∘ₘ μ) s = p * mass (L v) (P ∘ₘ μ) univ ∧
      mass (R v) (Q ∘ₘ μ) s = p * mass (R v) (Q ∘ₘ μ) univ ∧
      ∀ᵐ o ∂μ, cells (L v) P s o = p*cells (L v) P univ o ∧
        cells (R v) Q s o = p*cells (R v) Q univ o := by
  let p := mass (L v) (P ∘ₘ μ) s / mass (L v) (P ∘ₘ μ) univ
  have hx := h.left.mass_pos h.Lpos (P ∘ₘ μ)
  have hp : 0 ≤ p := div_nonneg (h.left.mass_bounds _ hs).1 hx.le
  have hp' : p ≤ 1 := (div_le_one hx).mpr (h.left.mass_le _ hs)
  have he : mass (L v) (P ∘ₘ μ) s = p * mass (L v) (P ∘ₘ μ) univ :=
    (div_mul_cancel₀ _ hx.ne').symm
  have hc := h.upper hs.compl
  rw [h.left.mass_compl _ hs,h.right.mass_compl _ hs,
    h.left.cells_compl P hs,h.right.cells_compl Q hs] at hc
  have hr := box_equality (M := M) (h.left.cells P hs) (h.right.cells Q hs)
    (h.left.cells P MeasurableSet.univ) (h.right.cells Q MeasurableSet.univ)
    ((h.relation hs).and (h.relation MeasurableSet.univ) |>.mono fun _ ho =>
      ⟨ho.1.1,ho.1.2,ho.2.2⟩)
    hp hp' he (h.upper hs) hc h.lower
  refine ⟨p,hp,hp',he,?_,hr⟩
  rw [← h.right.mean μ Q hs,← h.right.mean μ Q MeasurableSet.univ, ← integral_const_mul]
  exact integral_congr_ae (hr.mono fun _ ho => ho.2)

end LSV.Band
