module

public import LSV.SegmentImmersion
public import LSV.GridContinuousLimit

@[expose] public section

/-! §7. An event-wise criterion for immersion on a closed horizon.
For A in the joint past, its projection on the terminal base is already
base-past measurable.  This criterion survives completion and right limits
without postulating convergence of a reversed sequence of martingales. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

namespace Past

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {G F : Filtration I m}

def oneA (A : Set Ω) : Ω → ℝ := A.indicator (fun _ => 1)

lemma one_int {A : Set Ω} (hA : MeasurableSet[m] A) : Integrable (oneA A) P :=
  (integrable_const 1).indicator hA

lemma mul_event (A : Set Ω) (f : Ω → ℝ) : oneA A * f = A.indicator f := by
  ext x
  by_cases hx : x ∈ A <;> simp [oneA,hx]

omit [IsFiniteMeasure P] in
lemma integral_event {A : Set Ω} (hA : MeasurableSet[m] A) (f : Ω → ℝ) :
    (∫ x, (oneA A * f) x ∂P) = ∫ x in A, f x ∂P := by
  rw [mul_event,integral_indicator hA]

lemma projection_pair {g : MeasurableSpace Ω} (hg : g ≤ m) {A B : Set Ω}
    (hA : MeasurableSet[m] A) (_hB : MeasurableSet[m] B) :
    (∫ x in A, P[oneA B | g] x ∂P) =
    ∫ x, (P[oneA A | g] * P[oneA B | g]) x ∂P := by
  have hi : Integrable (oneA A * P[oneA B | g]) P := by
    rw [mul_event]
    exact integrable_condExp.indicator hA
  rw [← integral_event hA,← integral_condExp hg]
  exact integral_congr_ae
    (condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp hi (one_int hA))

lemma pair_swap {g : MeasurableSpace Ω} (hg : g ≤ m) {A B : Set Ω}
    (hA : MeasurableSet[m] A) (hB : MeasurableSet[m] B) :
    (∫ x in A, P[oneA B | g] x ∂P) = ∫ x in B, P[oneA A | g] x ∂P := by
  rw [projection_pair hg hA hB,projection_pair hg hB hA,mul_comm]

/-- Event dual. A witness may be any version, not necessarily the selected
conditional expectation. -/
structure Events (P : Measure Ω) (G F : Filtration I m) : Prop where
  sub : G ≤ F
  proj : ∀ t : I, ∀ A : Set Ω, MeasurableSet[F t] A →
    ∃ y : Ω → ℝ, StronglyMeasurable[G t] y ∧ Integrable y P ∧
      ∀ B : Set Ω, MeasurableSet[G 1] B → (∫ x in B, y x ∂P) = ∫ x in B, oneA A x ∂P

/-- Integrable terminal variables, not merely bounded indicators. -/
structure Preserves (P : Measure Ω) (G F : Filtration I m) : Prop where
  sub : G ≤ F
  ce : ∀ t : I, ∀ f : Ω → ℝ, StronglyMeasurable[G 1] f → Integrable f P →
    P[f | F t] =ᵐ[P] P[f | G t]

theorem events_of_indicators (h : G ≤ F)
    (hz : ∀ t : I, ∀ B : Set Ω, MeasurableSet[G 1] B →
      P[oneA B | F t] =ᵐ[P] P[oneA B | G t]) : Events P G F := by
  refine ⟨h,?_⟩
  intro t A hA
  have ha := F.le t _ hA
  refine ⟨P[oneA A | G t],stronglyMeasurable_condExp,integrable_condExp,?_⟩
  intro B hB
  have hb := G.le 1 _ hB
  rw [pair_swap (G.le t) hb ha, integral_congr_ae (ae_restrict_of_ae (hz t B hB).symm),
    setIntegral_condExp (F.le t) (one_int hb) hA]
  unfold oneA
  rw [setIntegral_indicator hb,setIntegral_indicator ha,inter_comm]

lemma event_pairing {g : MeasurableSpace Ω} (hg : g ≤ m) {A : Set Ω} (hA : MeasurableSet[m] A)
    {f : Ω → ℝ} (hm : StronglyMeasurable[g] f) (hi : Integrable f P) :
    Integrable (P[oneA A | g] * f) P ∧
    (∫ x, (P[oneA A | g] * f) x ∂P) = ∫ x in A, f x ∂P := by
  have ha : Integrable (oneA A * f) P := by rw [mul_event]; exact hi.indicator hA
  have he := condExp_mul_of_stronglyMeasurable_right hm ha (one_int hA)
  exact ⟨integrable_condExp.congr he,by rw [← integral_event hA,← integral_congr_ae he,
    integral_condExp hg]⟩

lemma Events.witness (h : Events P G F) (t : I) {A : Set Ω} (ha : MeasurableSet[F t] A) :
    ∃ y : Ω → ℝ, StronglyMeasurable[G t] y ∧ y =ᵐ[P] P[oneA A | G 1] := by
  obtain ⟨y,hy,hi,hp⟩ := h.proj t A ha
  refine ⟨y,hy,ae_eq_condExp_of_forall_setIntegral_eq (G.le 1)
    (one_int (F.le t _ ha)) (fun _ _ _ => hi.integrableOn)
    (fun B hB _ => hp B hB) ?_⟩
  exact (hy.mono (G.mono (show t ≤ 1 from le_top))).aestronglyMeasurable

lemma Events.set_balance (h : Events P G F) (t : I) {A : Set Ω} (ha : MeasurableSet[F t] A)
    {f : Ω → ℝ} (hm : StronglyMeasurable[G 1] f) (hi : Integrable f P) :
    (∫ x in A, P[f | G t] x ∂P) = ∫ x in A, f x ∂P := by
  obtain ⟨y,hy,hye⟩ := h.witness t ha
  have hA := F.le t _ ha
  have he := event_pairing (G.le 1) hA hm hi
  have hme : StronglyMeasurable[G 1] P[f | G t] :=
    stronglyMeasurable_condExp.mono (G.mono (show t ≤ 1 from le_top))
  have he' := event_pairing (P:=P) (G.le 1) hA hme integrable_condExp
  rw [← he'.2,← he.2,integral_congr_ae (hye.symm.mul
    (EventuallyEq.refl (ae P) P[f | G t])),integral_congr_ae
      (hye.symm.mul (EventuallyEq.refl (ae P) f))]
  have hk : Integrable (y * f) P := he.1.congr (hye.symm.mul (EventuallyEq.refl (ae P) f))
  rw [← integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hy hk hi),
    integral_condExp (G.le t)]

theorem Events.preserves (h : Events P G F) : Preserves P G F := by
  refine ⟨h.sub,?_⟩
  intro t f hm hi
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (F.le t) hi
    (fun _ _ _ => integrable_condExp.integrableOn)
    (fun _ ha _ => h.set_balance t ha hm hi) ?_
  exact (stronglyMeasurable_condExp.mono (h.sub t)).aestronglyMeasurable

theorem Preserves.events (h : Preserves P G F) : Events P G F :=
  events_of_indicators h.sub (fun t _ hb =>
    h.ce t _ (stronglyMeasurable_const.indicator hb) (one_int (G.le 1 _ hb)))

end Past
end LSV.RateControl
