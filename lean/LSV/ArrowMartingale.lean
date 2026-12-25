module

public import LSV.ArrowHistory

@[expose] public section

/-! # An actual continuous-time martingale indexed by all real times. -/
noncomputable section
open MeasureTheory Filter Set
namespace LSV.Arrows

theorem martingale_set {Ω T : Type*} [m : MeasurableSpace Ω] [Preorder T]
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration T m} {M : T → Ω → ℝ}
    (ha : ∀ s, Measurable[ℱ s] (M s)) (hi : ∀ s, Integrable (M s) P)
    (h : ∀ s t, s ≤ t → ∀ A : Set Ω, MeasurableSet[ℱ s] A →
      ∫ ω in A, M s ω ∂P = ∫ ω in A, M t ω ∂P) : Martingale M ℱ P := by
  refine ⟨fun s ↦ (ha s).stronglyMeasurable, ?_⟩
  intro s t hst
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hi t)
    (fun _ _ _ ↦ (hi s).integrableOn) (fun A hA _ ↦ h s t hst A hA)
    (ha s).stronglyMeasurable.aestronglyMeasurable).symm

variable {E : Type} [MeasurableSpace E] [Nonempty E] {τ : E → ℝ}
variable {Λ : Measure E} [IsFiniteMeasure Λ] {G : E → Sample E → ℝ}

theorem Good.event (h : Good τ Λ G) {s : ℝ} {A : Set (Sample E)}
    (hA : MeasurableSet[history τ s] A) (hz : ∀ e, τ e ≤ s → ∀ ω, G e ω = 0) :
    Good τ Λ (fun e ω ↦ A.indicator (G e) ω) := by
  classical
  have hAm : MeasurableSet A := (history τ).le s A hA
  refine ⟨h.meas.indicator (hAm.preimage measurable_snd), ?_,
    h.joint.indicator (hAm.preimage measurable_fst), ?_⟩
  · intro e ω η he
    rcases le_or_gt (τ e) s with hs | hs
    · simp [indicator_apply, hz e hs]
    · have eq : ω ∈ A ↔ η ∈ A := hA.2 ω η (he.mono fun _ hu ↦ lt_of_le_of_lt hu hs)
      simp only [indicator_apply,eq,h.causal e ω η he]
  · intro ω
    by_cases hω : ω ∈ A
    · simpa only [indicator_of_mem hω] using h.path ω
    · simp [indicator_of_notMem hω]

theorem Good.event_mean (h : Good τ Λ G) {s : ℝ} {A : Set (Sample E)}
    (hA : MeasurableSet[history τ s] A) (hz : ∀ e, τ e ≤ s → ∀ ω, G e ω = 0) :
    ∫ ω in A, comp Λ G ω ∂sample Λ = 0 := by
  have he : (A.indicator (comp Λ G)) =
      comp Λ (fun e ω ↦ A.indicator (G e) ω) := by
    funext ω
    by_cases hω : ω ∈ A
    · simp [comp,indicator_of_mem hω]
    · simp [comp,total,indicator_of_notMem hω]
  rw [← integral_indicator ((history τ).le _ _ hA), he]
  exact (h.event hA hz).centered.2

theorem Good.martingale (h : Good τ Λ G) (hτ : Measurable τ) :
    Martingale (paid τ Λ G) (history τ) (sample Λ) := by
  refine martingale_set (h.visible_paid hτ) (fun s ↦ (h.stop hτ s).centered.1) ?_
  intro s t hst A hA
  have hs := h.stop hτ s
  have ht := h.stop hτ t
  have he := (hs.sub ht).event_mean hA
    (by intro e he ω; simp [cut,he,he.trans hst])
  have hd : comp Λ (fun e ω ↦ cut τ s G e ω - cut τ t G e ω) =
      fun ω ↦ paid τ Λ G s ω - paid τ Λ G t ω := by
    funext ω
    unfold paid comp total
    rw [integral_sub (hs.path ω) (ht.path ω), Finset.sum_sub_distrib]
    ring
  rw [hd] at he
  change (∫ ω in A, comp Λ (cut τ s G) ω - comp Λ (cut τ t G) ω ∂sample Λ) = 0 at he
  rw [integral_sub hs.centered.1.integrableOn ht.centered.1.integrableOn] at he
  exact sub_eq_zero.mp he

end LSV.Arrows
