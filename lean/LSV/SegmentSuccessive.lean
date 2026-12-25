module

public import LSV.FillMixed

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
namespace LSV.Glue
variable {T Ω : Type*} [LinearOrder T] [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration T m}

/-- Cross compensation for two successive martingale pieces.
There is no assumption that the two increments are independent. -/
theorem successive {X Y : T → Ω → ℝ} (hx : Martingale X ℱ P) (hy : Martingale Y ℱ P)
    (xi : ∀ t, Integrable (fun ω ↦ X t ω ^ 2) P)
    (yi : ∀ t, Integrable (fun ω ↦ Y t ω ^ 2) P)
    (a : T) (hx' : ∀ s t, a ≤ s → s ≤ t → X s = X t)
    (hy' : ∀ t, t ≤ a → Y t = 0) :
    Martingale (fun t ω ↦ Y t ω * X t ω) ℱ P := by
  have hp (t) : Integrable (fun ω ↦ Y t ω * X t ω) P :=
    Fill.mixed_int ((hy.1 t).measurable.mono (ℱ.le t) le_rfl)
      ((hx.1 t).measurable.mono (ℱ.le t) le_rfl) (yi t) (xi t)
  have hafter {s t : T} (hs : a ≤ s) (hst : s ≤ t) {A} (hA : MeasurableSet[ℱ s] A) :
      (∫ ω in A, Y s ω * X s ω ∂P) = ∫ ω in A, Y t ω * X t ω ∂P := by
    have he := hx' s t hs hst
    rw [he]
    exact Fill.pull_past hy hst hA (he ▸ (hx.1 s).measurable) (hp t)
  refine Arrows.martingale_set (fun t ↦ (hy.1 t).measurable.mul (hx.1 t).measurable) hp ?_
  intro s t hst A hA
  rcases le_total a s with hs|hs
  · exact hafter hs hst hA
  rcases le_total t a with ht|ht
  · simp [hy' s hs,hy' t ht]
  rw [← hafter (le_refl a) ht (ℱ.mono hs A hA)]
  simp [hy' s hs,hy' a le_rfl]

structure SquarePieces (X C : T → Ω → ℝ) (ℱ : Filtration T m) (P : Measure Ω) : Prop where
  mart : Martingale X ℱ P
  bracket : Martingale (fun t ω ↦ X t ω ^ 2 - C t ω) ℱ P
  square : ∀ t, Integrable (fun ω ↦ X t ω ^ 2) P

theorem SquarePieces.combine {X C Y D : T → Ω → ℝ} (hx : SquarePieces X C ℱ P) (hy : SquarePieces Y D ℱ P)
    (a : T) (hx' : ∀ s t, a ≤ s → s ≤ t → X s = X t)
    (hy' : ∀ t, t ≤ a → Y t = 0) :
    SquarePieces (X + Y) (C + D) ℱ P := by
  have h := successive hx.mart hy.mart hx.square hy.square a hx' hy'
  refine ⟨hx.mart.add hy.mart, ?_, ?_⟩
  · convert (hx.bracket.add hy.bracket).add (h.smul 2) using 1
    funext t ω
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · intro t
    refine (((hx.square t).add (hy.square t)).add ((h.integrable t).const_mul 2)).congr ?_
    filter_upwards with ω
    simp only [Pi.add_apply]
    ring

end LSV.Glue
