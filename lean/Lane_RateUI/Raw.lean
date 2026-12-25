module

public import Lane_RateUI.PastLimit
public import Lane_RateUI.Closed
public import Lane_RateUI.EventCriterion

@[expose] public section

/-! §7 The raw conditional law identity on the limiting probability space. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.Glue
open scoped BoundedContinuousFunction
namespace Past

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] (H : Stops Z)

namespace Stops

variable {M : ℕ → ProbabilityMeasure (joint Z)} {ν : ProbabilityMeasure (joint Z)}
  {Q : ProbabilityMeasure Z} {q : I → ProbabilityMeasure ℝ} {φ : ℕ → ℕ}

lemma raw_cond (L : ContinuousLimit q Q M ν) (hm : StrictMono φ)
    (hg : ∀ n, H.atGrid Q (M n) (φ n)) (t : I)
    {f : Z → ℝ} (hf : Measurable f) (hi : Integrable f (Q : Measure Z))
    :
    (ν : Measure (joint Z))[f ∘ Prod.snd | H.combined t] =ᵐ[(ν : Measure (joint Z))]
      (Q : Measure Z)[f | H.raw t] ∘ Prod.snd := by
  let g := (Q : Measure Z)[f | H.raw t]
  have hs : StronglyMeasurable[H.raw t] g := stronglyMeasurable_condExp
  have hgm := (hs.mono (H.raw.le t)).measurable
  have ha : Measurable[H.combined t,H.raw t] (Prod.snd : joint Z → Z) :=
    fun _ hA => H.lifted_le t _ ⟨_,hA,rfl⟩
  have hp : MeasurePreserving Prod.snd (ν : Measure (joint Z)) (Q : Measure Z) :=
    ⟨measurable_snd,congrArg Subtype.val L.base⟩
  have hf' := (hp.integrable_comp hf.aestronglyMeasurable).mpr hi
  have hg' := (hp.integrable_comp hgm.aestronglyMeasurable).mpr integrable_condExp
  have hc : Centered (Q : Measure Z) (H.cut t) (f-g) :=
    centered_residual (H.cut_meas t) hi
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (H.combined.le t) hf'
    (fun _ _ _ => hg'.integrableOn) ?_ (hs.comp_measurable ha).aestronglyMeasurable
  intro A hA _
  have he := H.joint_zero (hf'.sub hg') t
    (fun ι _ r ψ hψ => H.pairing_zero L hm hg t (hf.sub hgm) hc r ψ hψ) hA
  simp only [Pi.sub_apply] at he
  rw [integral_sub hf'.integrableOn hg'.integrableOn] at he
  exact (sub_eq_zero.mp he).symm

theorem raw_equality (L : ContinuousLimit q Q M ν) (hm : StrictMono φ)
    (hg : ∀ n, H.atGrid Q (M n) (φ n)) (t : I) {f : Z → ℝ}
    (hf : Measurable f) (hi : Integrable f (Q : Measure Z)) :
    (ν : Measure (joint Z))[f ∘ Prod.snd | H.combined t] =ᵐ[(ν : Measure (joint Z))]
      (ν : Measure (joint Z))[f ∘ Prod.snd | H.lifted t] := by
  let g := (Q : Measure Z)[f | H.raw t]
  have hs : StronglyMeasurable[H.raw t] g := stronglyMeasurable_condExp
  have ha : Measurable[H.lifted t,H.raw t] (Prod.snd : joint Z → Z) :=
    fun _ hA => ⟨_,hA,rfl⟩
  have hp : MeasurePreserving Prod.snd (ν : Measure (joint Z)) (Q : Measure Z) :=
    ⟨measurable_snd,congrArg Subtype.val L.base⟩
  have hgi : Integrable (g ∘ Prod.snd) (ν : Measure (joint Z)) :=
    (hp.integrable_comp (hs.mono (H.raw.le t)).aestronglyMeasurable).mpr integrable_condExp
  have he := H.raw_cond L hm hg t hf hi
  refine he.trans ?_
  have he' := condExp_congr_ae (m:=H.lifted t) he
  rw [condExp_of_stronglyMeasurable (H.lifted.le t) (hs.comp_measurable ha) hgi] at he'
  exact he'.symm.trans (condExp_condExp_of_le (H.lifted_le t) (H.combined.le t))

theorem raw_events (L : ContinuousLimit q Q M ν) (hm : StrictMono φ)
    (hg : ∀ n, H.atGrid Q (M n) (φ n)) :
    Events (ν : Measure (joint Z)) H.lifted H.combined := by
  refine events_of_indicators H.lifted_le ?_
  rintro t _ ⟨D,hD,rfl⟩
  have h := H.raw.le 1 D hD
  have he : oneA ((Prod.snd : joint Z → Z) ⁻¹' D) = oneA D ∘ Prod.snd := by
    ext x
    by_cases hx : x.2 ∈ D <;> simp [oneA,hx]
  rw [he]
  exact H.raw_equality L hm hg t (measurable_const.indicator h) (one_int h)

theorem raw_immersion (L : ContinuousLimit q Q M ν) (hm : StrictMono φ)
    (hg : ∀ n, H.atGrid Q (M n) (φ n)) :
    Preserves (ν : Measure (joint Z)) H.lifted H.combined :=
  (H.raw_events L hm hg).preserves

end Stops
end Past
end LSV.RateControl
