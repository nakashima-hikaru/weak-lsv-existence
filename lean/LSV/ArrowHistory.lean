module

public import LSV.ArrowMeasurable
public import LSV.ArrowTelescoping
public import Mathlib.Probability.Martingale.Basic

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
namespace LSV.Arrows

/-! # Actual arrow history and compensated rewards
The sigma-field excludes the random number of future points, their
locations, and the order of the sampling variables. -/
variable {E : Type} [MeasurableSpace E]

@[instance_reducible] def seen (τ : E → ℝ) (t : ℝ) : MeasurableSpace (Sample E) where
  MeasurableSet' A := MeasurableSet A ∧
    ∀ ω η, Agree (fun e ↦ τ e ≤ t) ω η → (ω ∈ A ↔ η ∈ A)
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ _ _ ↦ Iff.rfl⟩
  measurableSet_compl _ h := ⟨h.1.compl, fun ω η ha ↦ not_congr (h.2 ω η ha)⟩
  measurableSet_iUnion f h := by
    refine ⟨MeasurableSet.iUnion fun i ↦ (h i).1, fun ω η ha ↦ ?_⟩
    simp only [mem_iUnion]
    exact exists_congr (fun i ↦ (h i).2 ω η ha)

def history (τ : E → ℝ) : Filtration ℝ (inferInstance : MeasurableSpace (Sample E)) where
  seq := seen τ
  mono' := fun _ _ h _ ha ↦ ⟨ha.1, fun _ω _η hb ↦ ha.2 _ _ (hb.mono fun _ he ↦ he.trans h)⟩
  le' := fun _ _ h ↦ h.1

variable {τ : E → ℝ}

theorem visible {A : Type} [MeasurableSpace A] {t : ℝ} {f : Sample E → A}
    (hm : Measurable f) (hc : ∀ ω η, Agree (fun e ↦ τ e ≤ t) ω η → f ω = f η) :
    Measurable[history τ t] f := by
  intro B hB
  refine ⟨hm hB, fun ω η h ↦ ?_⟩
  simp only [mem_preimage,hc ω η h]

theorem visible_node {C : Type} [MeasurableSpace C]
    [AddCommGroup C] [MeasurableAdd₂ C] [MeasurableSub₂ C]
    (hτ : Measurable τ) {act : E → C → C} (ha : Measurable (Function.uncurry act))
    (k₀ : C) (t : ℝ) :
    Measurable[history τ t] (fun ω ↦ node τ act k₀ ω t) :=
  visible ((measurable_node hτ ha k₀).comp (measurable_id.prodMk measurable_const))
    (fun _ _ h ↦ node_agree τ act k₀ h)

def cut (τ : E → ℝ) (t : ℝ) (G : E → Sample E → ℝ) (e : E) (ω : Sample E) :=
  if τ e ≤ t then G e ω else 0

def comp (Λ : Measure E) (G : E → Sample E → ℝ) (ω : Sample E) :=
  total ω (fun e ↦ G e ω) - ∫ e, G e ω ∂Λ

def paid (τ : E → ℝ) (Λ : Measure E) (G : E → Sample E → ℝ) (t : ℝ) :=
  comp Λ (cut τ t G)

variable [Nonempty E] {Λ : Measure E} [IsFiniteMeasure Λ]
variable {G : E → Sample E → ℝ}

/-- Every observed sum and compensator is integrable, including for
the linear-growth rewards needed to prove the quadratic variation. -/
structure Good (τ : E → ℝ) (Λ : Measure E) (G : E → Sample E → ℝ) : Prop where
  meas : Measurable (Function.uncurry G)
  causal : Causal τ G
  joint : Integrable (fun p : Sample E × E ↦ G p.2 p.1) ((sample Λ).prod Λ)
  path : ∀ ω, Integrable (fun e ↦ G e ω) Λ

theorem of_majorant (hG : Measurable (Function.uncurry G)) (hc : Causal τ G)
    {W : Sample E → ℝ} (hW : Integrable W (sample Λ)) (hb : ∀ e ω, |G e ω| ≤ W ω) :
    Good τ Λ G := by
  refine ⟨hG,hc, (hW.comp_fst Λ).mono' (hG.comp measurable_swap).aestronglyMeasurable ?_, ?_⟩
  · exact ae_of_all _ (fun p ↦ by rw [Real.norm_eq_abs]; exact hb p.2 p.1)
  · intro ω
    refine (integrable_const (μ := Λ) (W ω)).mono'
      (hG.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
    exact ae_of_all _ (fun e ↦ by rw [Real.norm_eq_abs]; exact hb e ω)

theorem of_bounded (Λ : Measure E) [IsFiniteMeasure Λ]
    (hG : Measurable (Function.uncurry G)) (hc : Causal τ G)
    {C : ℝ} (hb : ∀ e ω, |G e ω| ≤ C) : Good τ Λ G :=
  of_majorant hG hc (integrable_const C) hb

omit [IsFiniteMeasure Λ] in
theorem Good.stop (h : Good τ Λ G) (hτ : Measurable τ) (t : ℝ) :
    Good τ Λ (cut τ t G) := by
  refine ⟨Measurable.ite (measurableSet_le (hτ.comp measurable_fst) measurable_const)
    h.meas measurable_const, ?_, ?_, ?_⟩
  · intro e ω η he
    simp [cut,h.causal _ _ _ he]
  · exact h.joint.indicator (measurableSet_le (hτ.comp measurable_snd) (measurable_const (a:=t)))
  · intro ω
    exact (h.path ω).indicator (measurableSet_le hτ (measurable_const (a:=t)))

omit [IsFiniteMeasure Λ] in
theorem Good.sub {J : E → Sample E → ℝ} (h : Good τ Λ G) (k : Good τ Λ J) :
    Good τ Λ (fun e ω ↦ G e ω - J e ω) :=
  ⟨h.meas.sub k.meas, fun e ω η he ↦ congrArg₂ (· - ·) (h.causal e ω η he)
    (k.causal e ω η he), h.joint.sub k.joint, fun ω ↦ (h.path ω).sub (k.path ω)⟩

theorem Good.centered (h : Good τ Λ G) :
    Integrable (comp Λ G) (sample Λ) ∧ ∫ ω, comp Λ G ω ∂sample Λ = 0 := by
  obtain ⟨hi,he⟩ := campbell Λ h.meas h.causal h.joint
  refine ⟨hi.sub h.joint.integral_prod_left, ?_⟩
  unfold comp
  rw [integral_sub hi h.joint.integral_prod_left, he,sub_self]

theorem Good.visible_paid (h : Good τ Λ G) (hτ : Measurable τ) (t : ℝ) :
    Measurable[history τ t] (paid τ Λ G t) := by
  have hm := (h.stop hτ t).meas
  have hf : Measurable (Function.uncurry (fun ω e ↦ cut τ t G e ω)) :=
    hm.comp measurable_swap
  refine visible ((measurable_total measurable_id hf).sub
    hf.stronglyMeasurable.integral_prod_right.measurable) ?_
  intro ω η he
  have e : (fun a ↦ cut τ t G a ω) = (fun a ↦ cut τ t G a η) := by
    funext a
    unfold cut
    split
    · rename_i ha
      exact h.causal _ _ _ (he.mono fun _ hv ↦ (le_of_lt hv).trans ha)
    · rfl
  unfold paid comp
  rw [e,he ℝ (fun a ↦ cut τ t G a η) (by intro a ha; simp [cut,ha])]

end LSV.Arrows
