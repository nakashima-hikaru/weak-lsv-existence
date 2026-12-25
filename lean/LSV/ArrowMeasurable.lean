module

public import LSV.ArrowNode

@[expose] public section

noncomputable section
open MeasureTheory
namespace LSV.Arrows

variable {E C A : Type} {τ : E → ℝ}

/-! # Joint measurability of pre-jump states and right-continuous states. -/
variable [MeasurableSpace E] [MeasurableSpace C]
variable (hτ : Measurable τ)
include hτ in
theorem measurable_before [AddCommMonoid A] [MeasurableSpace A] [MeasurableAdd₂ A]
    {g : E → Sample E → A} (hg : Measurable (Function.uncurry g)) :
    Measurable (fun z : Sample E × ℝ ↦ before τ z.1 z.2 (fun e ↦ g e z.1)) := by
  unfold before
  apply measurable_total measurable_fst
  change Measurable (fun p : (Sample E × ℝ) × E ↦ if τ p.2 < p.1.2 then g p.2 p.1.1 else 0)
  exact Measurable.ite (measurableSet_lt (hτ.comp measurable_snd) measurable_fst.snd)
    (hg.comp (measurable_snd.prodMk measurable_fst.fst)) measurable_const

include hτ in
theorem measurable_through [AddCommMonoid A] [MeasurableSpace A] [MeasurableAdd₂ A]
    {g : E → Sample E → A} (hg : Measurable (Function.uncurry g)) :
    Measurable (fun z : Sample E × ℝ ↦ through τ z.1 z.2 (fun e ↦ g e z.1)) := by
  unfold through
  apply measurable_total measurable_fst
  change Measurable (fun p : (Sample E × ℝ) × E ↦ if τ p.2 ≤ p.1.2 then g p.2 p.1.1 else 0)
  exact Measurable.ite (measurableSet_le (hτ.comp measurable_snd) measurable_fst.snd)
    (hg.comp (measurable_snd.prodMk measurable_fst.fst)) measurable_const

variable [AddCommGroup C] [MeasurableAdd₂ C] [MeasurableSub₂ C]
variable {act : E → C → C} (ha : Measurable (Function.uncurry act)) (k₀ : C)
include ha hτ

theorem measurable_iter (n : ℕ) :
    Measurable (fun z : Sample E × ℝ ↦ iter τ act k₀ n z.1 z.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [iter]
    apply measurable_const.add
    apply measurable_before (τ := τ) hτ
      (g := fun e ω ↦ act e (iter τ act k₀ n ω (τ e)) - iter τ act k₀ n ω (τ e))
    have h : Measurable (fun p : E × Sample E ↦ iter τ act k₀ n p.2 (τ p.1)) :=
      ih.comp (measurable_snd.prodMk (hτ.comp measurable_fst))
    exact (ha.comp (measurable_fst.prodMk h)).sub h

theorem measurable_left : Measurable (fun z : Sample E × ℝ ↦ left τ act k₀ z.1 z.2) := by
  have h : Measurable (fun p : ℕ × (Sample E × ℝ) ↦ iter τ act k₀ p.1 p.2.1 p.2.2) :=
    measurable_from_prod_countable_right (fun n ↦ measurable_iter hτ ha k₀ n)
  have e : (fun z : Sample E × ℝ ↦ left τ act k₀ z.1 z.2) =
      (fun z ↦ iter τ act k₀ z.1.1 z.1 z.2) := by
    funext z
    exact left_iter τ act k₀ _ _ _ (prior_le τ _ _)
  rw [e]
  exact h.comp (measurable_fst.fst.prodMk measurable_id)

theorem measurable_jump : Measurable (Function.uncurry (jump τ act k₀)) := by
  have h : Measurable (fun p : E × Sample E ↦ left τ act k₀ p.2 (τ p.1)) :=
    (measurable_left hτ ha k₀).comp (measurable_snd.prodMk (hτ.comp measurable_fst))
  exact (ha.comp (measurable_fst.prodMk h)).sub h

theorem measurable_node : Measurable (fun z : Sample E × ℝ ↦ node τ act k₀ z.1 z.2) :=
  measurable_const.add (measurable_through hτ (g := jump τ act k₀) (measurable_jump hτ ha k₀))

end LSV.Arrows
