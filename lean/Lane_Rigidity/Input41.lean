/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
The auxiliary rigidity argument as applied to the original kernels on (0,∞).
The input inequality has the genuine limsup formulation.
-/
module

public import Lane_Rigidity.RawLevels

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Young
open Rigidity

def rawTriple (p q : ProbabilityMeasure V) : Triple I :=
  (pack p, pack q, clipLevel (rawMoment p).toReal)

theorem rawTriple_eq (p q : ProbabilityMeasure V) :
    rawTriple p q = centre unitHeight (pack p) (pack q) := by
  rw [centre,moment_pack]
  rfl

theorem rawTriple_measurable {X : Type*} [MeasurableSpace X] {p q : X → ProbabilityMeasure V}
    (hp : Measurable p) (hq : Measurable q) :
    Measurable (fun x => rawTriple (p x) (q x)) :=
  (pack_measurable.comp hp).prodMk ((pack_measurable.comp hq).prodMk
    (clipLevel_measurable.comp (rawMoment_measurable.comp hp).ennreal_toReal))

def sizeBiased (p q : ProbabilityMeasure V) : Prop :=
  (0 < rawMoment p ∧ rawMoment p < ⊤) ∧
    (p : Measure V).withDensity (density value) = rawMoment p • (q : Measure V)

theorem eval_pack (f : C(I,ℝ)) (p : ProbabilityMeasure V) :
    eval f (pack p) = ∫ x, f (embed x) ∂(p : Measure V) :=
  integral_map embed_measurable.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable

/-- Exactly the closed identity passed through the Young kernel. -/
theorem residual_exact {p q : ProbabilityMeasure V} (h : sizeBiased p q) (f : C(I,ℝ)) :
    residual unitHeight f (rawTriple p q) = 0 := by
  let m := (rawMoment p).toReal
  have hm : 0 < m := ENNReal.toReal_pos h.1.1.ne' h.1.2.ne
  let g : V → ℝ := fun x => (1-unitHeight (embed x))*f (embed x)
  have he : (∫ x, unitHeight (embed x) * f (embed x) ∂(p : Measure V)) =
      m * ∫ x, g x ∂(q : Measure V) := by
    calc
      _ = ∫ x, g x ∂(p : Measure V).withDensity (density value) := by
        rw [integral_withDensity_eq_integral_toReal_smul
          (show Measurable (density value) from measurable_subtype_coe.ennreal_ofReal)
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        apply integral_congr_ae
        refine Eventually.of_forall fun x => ?_
        have hx : 0 < value x := x.property
        simp only [smul_eq_mul,density,ENNReal.toReal_ofReal hx.le]
        change level (value x) * f (embed x) =
          value x * ((1-level (value x))*f (embed x))
        rw [← mul_assoc,← (div_eq_iff (sub_pos.mpr (level_mem hx).2).ne').mp
          (level_inverse hx)]
      _ = _ := by rw [h.2,integral_smul_measure,smul_eq_mul]
  change (1-(clipLevel m).val) * eval (unitHeight*f) (pack p) -
    (clipLevel m).val * eval ((1-unitHeight)*f) (pack q) = 0
  rw [clipLevel_val hm,eval_pack,eval_pack]
  change (1-level m) * (∫ x, unitHeight (embed x) * f (embed x) ∂(p : Measure V)) -
    level m * (∫ x, g x ∂(q : Measure V)) = 0
  rw [he,← mul_assoc,mul_comm (1-level m),← (div_eq_iff (sub_pos.mpr
    (level_mem hm).2).ne').mp (level_inverse hm),sub_self]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

def sample (f : V → ℝ) (p : ProbabilityMeasure V) : ℝ :=
  ∫ x, f x ∂(p : Measure V)

/-- The two weak-star convergences and the one-sided product estimate (4.1). -/
structure Input41 (μ : Measure X) (p q : ℕ → X → ProbabilityMeasure V)
    (r s : X → ProbabilityMeasure V) : Prop where
  mp : ∀ n, Measurable (p n)
  mq : ∀ n, Measurable (q n)
  mr : Measurable r
  ms : Measurable s
  exactRow : ∀ j, ∀ᵐ x ∂μ, sizeBiased (p j x) (q j x)
  left : ∀ f : V → ℝ, Continuous f → (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
    WeakStar μ (fun j x => sample f (p j x)) (fun x => sample f (r x))
  right : ∀ f : V → ℝ, Continuous f → (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
    WeakStar μ (fun j x => sample f (q j x)) (fun x => sample f (s x))
  joint : ∀ f : V → ℝ, Continuous f → (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
    ∀ u : X → ℝ, Integrable u μ → (∀ x, 0 ≤ u x) →
    limsup (fun j => ∫ x, u x * (sample f (p j x) * sample f (q j x)) ∂μ) atTop ≤
      ∫ x, u x * (sample f (r x) * sample f (s x)) ∂μ

variable {p q : ℕ → X → ProbabilityMeasure V} {r s : X → ProbabilityMeasure V}

omit [IsFiniteMeasure μ] in
theorem Input41.compact (h : Input41 μ p q r s) :
    OneSided μ (fun j x => rawTriple (p j x) (q j x))
      (pack ∘ r) (pack ∘ s) unitHeight := by
  have hread (f : UnitTest I) (y : ProbabilityMeasure V) :
      eval f.val (pack y) = sample (f.val ∘ embed) y := eval_pack _ _
  have hreadP (f : UnitTest I) (y w : ProbabilityMeasure V) :
      obsP f.val (rawTriple y w) = sample (f.val ∘ embed) y := hread _ _
  have hreadQ (f : UnitTest I) (y w : ProbabilityMeasure V) :
      obsQ f.val (rawTriple y w) = sample (f.val ∘ embed) w := hread _ _
  constructor
  · intro f
    simp only [Function.comp_apply,hreadP,hread]
    exact h.left _ (f.val.continuous.comp embed_continuous) (fun v => f.2 (embed v))
  · intro f
    simp only [Function.comp_apply,hreadQ,hread]
    exact h.right _ (f.val.continuous.comp embed_continuous) (fun v => f.2 (embed v))
  · intro f u hu hun ε hε
    simp only [Function.comp_apply,obsPQ,ContinuousMap.mul_apply,hreadP,hreadQ,hread]
    have hh := h.joint _ (f.val.continuous.comp embed_continuous)
      (fun v => f.2 (embed v)) u hu hun
    have hbound (y : ProbabilityMeasure V) : 0 ≤ sample (f.val ∘ embed) y ∧
        sample (f.val ∘ embed) y ≤ 1 := by
      rw [← hread]
      exact eval_unit f.2 _
    refine (eventually_lt_add_pos_of_limsup_le ?_ hh hε).mono (fun _ ht => ht.le)
    apply isBoundedUnder_of
    refine ⟨∫ x, u x ∂μ,fun j => integral_mono_of_nonneg ?_ hu ?_⟩
    · exact Eventually.of_forall fun x => mul_nonneg (hun x)
        (mul_nonneg (hbound (p j x)).1 (hbound (q j x)).1)
    · exact Eventually.of_forall fun x => mul_le_of_le_one_right (hun x)
        ((mul_le_of_le_one_left (hbound (q j x)).1 (hbound (p j x)).2).trans (hbound (q j x)).2)
  · exact fun f j => (h.exactRow j).mono (fun _ hx => residual_exact hx f)

end LSV.Young
