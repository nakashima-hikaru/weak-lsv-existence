module

public import LSV.ArrowBracket
public import Mathlib.Topology.Order.Cadlag

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
namespace LSV.Arrows

/-! # Paths of the compensated clock reward, under continuous time changes -/
variable {E A T : Type} {τ : E → ℝ}
variable [TopologicalSpace T] [LinearOrder T] {r : T → ℝ}

theorem eventually_right [AddCommMonoid A] (τ : E → ℝ) (ω : Sample E)
    (f : E → A) (hr : Continuous r) (hm : Monotone r) (t : T) :
    ∀ᶠ u in 𝓝[≥] t, through τ ω (r u) f = through τ ω (r t) f := by
  have h : ∀ᶠ u in 𝓝[≥] t, ∀ i : Fin ω.1, τ (ω.2 i.val) ≤ r u ↔ τ (ω.2 i.val) ≤ r t := by
    rw [eventually_all]
    intro i
    rcases le_or_gt (τ (ω.2 i.val)) (r t) with hi|hi
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact iff_of_true (hi.trans (hm hu)) hi
    · filter_upwards [(hr.continuousAt.eventually (gt_mem_nhds hi)).filter_mono
        nhdsWithin_le_nhds] with u hu
      exact iff_of_false (not_le.mpr hu) hi.not_ge
  filter_upwards [h] with u hu
  unfold through total
  apply Finset.sum_congr rfl
  intro i _
  simp only [hu i]

theorem eventually_left [AddCommMonoid A] (τ : E → ℝ) (ω : Sample E)
    (f : E → A) (hr : Continuous r) (hm : StrictMono r) (t : T) :
    ∀ᶠ u in 𝓝[<] t, through τ ω (r u) f = before τ ω (r t) f := by
  have h : ∀ᶠ u in 𝓝[<] t, ∀ i : Fin ω.1, τ (ω.2 i.val) ≤ r u ↔ τ (ω.2 i.val) < r t := by
    rw [eventually_all]
    intro i
    rcases lt_or_ge (τ (ω.2 i.val)) (r t) with hi|hi
    · filter_upwards [(hr.continuousAt.eventually (lt_mem_nhds hi)).filter_mono
        nhdsWithin_le_nhds] with u hu
      exact iff_of_true (le_of_lt hu) hi
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact iff_of_false (not_le.mpr ((hm hu).trans_le hi)) hi.not_gt
  filter_upwards [h] with u hu
  unfold through before total
  apply Finset.sum_congr rfl
  intro i _
  simp only [hu i]

theorem through_cadlag [AddCommMonoid A] [TopologicalSpace A] (τ : E → ℝ) (ω : Sample E)
    (f : E → A) (hr : Continuous r) (hm : StrictMono r) :
    IsCadlag (fun t ↦ through τ ω (r t) f) :=
  ⟨fun t ↦ tendsto_const_nhds.congr' (((eventually_right τ ω f hr hm.monotone t).filter_mono (nhdsWithin_mono t Ioi_subset_Ici_self)).mono (fun _ h ↦ h.symm)),
    fun t ↦ ⟨_,tendsto_const_nhds.congr' ((eventually_left τ ω f hr hm t).mono (fun _ h ↦ h.symm))⟩⟩

theorem jump_bound {ω : Sample E} (h : DistinctTimes τ ω)
    {f : E → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ a, |f a| ≤ c) (t : ℝ) :
    |through τ ω t f - before τ ω t f| ≤ c := by
  have he : through τ ω t f - before τ ω t f =
      ∑ i : Fin ω.1, if τ (ω.2 i.val) = t then f (ω.2 i.val) else 0 := by
    unfold through before total
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_trichotomy (τ (ω.2 i.val)) t with h|h|h
    · simp [h,h.le,h.ne]
    · simp [h]
    · simp [h.not_ge,h.not_gt,h.ne']
  rw [he]
  by_cases hi : ∃ i : Fin ω.1, τ (ω.2 i.val) = t
  · obtain ⟨i,hi⟩ := hi
    rw [Finset.sum_eq_single i]
    · simpa [hi] using hf (ω.2 i.val)
    · exact fun j _ hji ↦ ite_eq_right (fun hj ↦ hji (h (hj.trans hi.symm)))
    · simp
  · push Not at hi
    simpa [hi] using hc

variable [MeasurableSpace E] [Nonempty E] {Λ : Measure E} [IsFiniteMeasure Λ]
variable {G : E → Sample E → ℝ}

omit [IsFiniteMeasure Λ] in
theorem Good.continuous_compensator (h : Good τ Λ G) (hτ : Measurable τ)
    (hd : ∀ t, ∀ᵐ e ∂Λ, τ e ≠ t) (ω : Sample E) :
    Continuous (fun t ↦ compensator τ Λ G t ω) := by
  apply continuous_iff_continuousAt.2
  intro t
  apply tendsto_integral_filter_of_dominated_convergence (fun e ↦ |G e ω|)
  · exact Eventually.of_forall (fun v ↦ ((h.stop hτ v).path ω).aestronglyMeasurable)
  · refine Eventually.of_forall fun v ↦ ae_of_all _ fun e ↦ ?_
    by_cases he : τ e ≤ v <;> simp [cut, he]
  · exact (h.path ω).abs
  · filter_upwards [hd t] with e he
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne he with hl|hl
    · filter_upwards [lt_mem_nhds hl] with u hu
      simp [cut,hl.le,hu.le]
    · filter_upwards [gt_mem_nhds hl] with u hu
      simp [cut,hl.not_ge,hu.not_ge]

omit [IsFiniteMeasure Λ] in
theorem Good.paths (h : Good τ Λ G) (hτ : Measurable τ)
    (hd : ∀ t, ∀ᵐ e ∂Λ, τ e ≠ t) (ω : Sample E) (hr : Continuous r) (hm : StrictMono r) :
    IsCadlag (fun t ↦ paid τ Λ G (r t) ω) :=
  (through_cadlag τ ω (fun e ↦ G e ω) hr hm).sub
    (((h.continuous_compensator hτ hd ω).comp hr).isCadlag)

omit [IsFiniteMeasure Λ] in
theorem Good.jumps [OrderTopology T] (h : Good τ Λ G) (hτ : Measurable τ)
    (hd : ∀ t, ∀ᵐ e ∂Λ, τ e ≠ t) {ω : Sample E} (hω : DistinctTimes τ ω)
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ e, |G e ω| ≤ c)
    (hr : Continuous r) (hm : StrictMono r) (t : T) :
    |paid τ Λ G (r t) ω - Function.leftLim (fun u ↦ paid τ Λ G (r u) ω) t| ≤ c := by
  by_cases h0 : 𝓝[<] t = ⊥
  · simpa [leftLim_eq_of_eq_bot _ h0] using hc
  have : (𝓝[<] t).NeBot := ⟨h0⟩
  have ht : Tendsto (fun v ↦ paid τ Λ G (r v) ω) (𝓝[<] t)
      (𝓝 (before τ ω (r t) (fun a ↦ G a ω) - compensator τ Λ G (r t) ω)) :=
    (tendsto_const_nhds.congr' ((eventually_left τ ω (fun e ↦ G e ω) hr hm t).mono (fun _ h ↦ h.symm))).sub
      (((h.continuous_compensator hτ hd ω).comp hr).continuousWithinAt)
  rw [leftLim_eq_of_tendsto ht]
  change |(through τ ω (r t) (fun a ↦ G a ω) - compensator τ Λ G (r t) ω) - _| ≤ c
  rw [sub_sub_sub_cancel_right]
  exact jump_bound hω hc hb _

end LSV.Arrows
