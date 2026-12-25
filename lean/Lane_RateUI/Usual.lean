module

public import Lane_RateUI.Completion
public import Lane_RateUI.Raw

@[expose] public section

/-! §7. Usual immersion. Project a joint-past event on the terminal base
once; completeness gives simultaneous measurability of this chosen version
at each later time. No right-continuity of the raw base is assumed. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

namespace Past

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {G F : Filtration I m}

lemma right_sub (h : G ≤ F) : G.rightCont ≤ F.rightCont := by
  intro t
  by_cases ht : IsMax t
  · rw [G.rightCont_eq_of_isMax ht,F.rightCont_eq_of_isMax ht]
    exact h t
  · rw [G.rightCont_eq_of_not_isMax ht,F.rightCont_eq_of_not_isMax ht]
    exact iInf_mono fun s => iInf_mono fun _ => h s

lemma right_le {t u : I} (h : t < u) : F.rightCont t ≤ F u := by
  rw [F.rightCont_eq_of_not_isMax (not_isMax_iff.mpr ⟨u,h⟩)]
  exact iInf₂_le u h

omit [IsFiniteMeasure P] in
lemma right_complete [G.IsComplete P] : G.rightCont.IsComplete P := by
  constructor
  intro A h t
  exact G.le_rightCont t A (Filtration.IsComplete.measurableSet_of_null h t)

lemma Events.full_projection [G.IsComplete P] (h : Events P G F) (t : I) {A : Set Ω}
    (ha : MeasurableSet[F t] A) : Measurable[G t] P[oneA A | G 1] := by
  obtain ⟨y,hy,he⟩ := h.witness t ha
  intro B hB
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) (hy.measurable hB) ?_
  filter_upwards [he] with x hx
  simp only [mem_preimage,hx]

theorem Events.right [G.IsComplete P] (h : Events P G F) :
    Events P G.rightCont F.rightCont := by
  refine ⟨right_sub h.sub,?_⟩
  intro t A ha
  have hi := one_int (P:=P) (F.rightCont.le t A ha)
  have ht : IsMax (1 : I) := isMax_top
  have hm : Measurable[G.rightCont t] P[oneA A | G 1] := by
    by_cases hmax : IsMax t
    · rw [F.rightCont_eq_of_isMax hmax] at ha
      rw [G.rightCont_eq_of_isMax hmax]
      exact h.full_projection t ha
    · rw [G.rightCont_eq_of_not_isMax hmax]
      intro B hB
      refine MeasurableSpace.measurableSet_iInf.mpr fun u =>
        MeasurableSpace.measurableSet_iInf.mpr fun hu => ?_
      exact h.full_projection u (right_le (F:=F) hu A ha) hB
  refine ⟨_,hm.stronglyMeasurable,integrable_condExp,?_⟩
  intro B hb
  rw [G.rightCont_eq_of_isMax ht] at hb
  exact setIntegral_condExp (G.le 1) hi hb

def usual (P : Measure Ω) (G : Filtration I m) := (fill P G).rightCont

lemma usual_complete (P : Measure Ω) (G : Filtration I m) :
    (usual P G).IsComplete P.completion := by
  let := fill_complete P G
  exact right_complete

lemma usual_past (P : Measure Ω) (G : Filtration I m) (t : I) :
    Measurable[usual P G t,G t] (forget P) :=
  (fill_past P G t).mono ((fill P G).le_rightCont t) le_rfl

theorem Events.usual_preserves (h : Events P G F) :
    Preserves P.completion (usual P G) (usual P F) := by
  let := fill_complete P G
  let := completion_finite P
  exact h.fill.right.preserves

omit [IsFiniteMeasure P] in
/-- Transfer actual real martingales (one coordinate or one compensated product). -/
theorem Preserves.martingale (h : Preserves P G F)
    {X : I → Ω → ℝ} (hx : Martingale X G P) : Martingale X F P := by
  refine ⟨fun i => (hx.1 i).mono (h.sub i),?_⟩
  intro i j hij
  have hm := (hx.1 j).mono (G.mono (show j ≤ 1 from le_top))
  exact (h.ce i _ hm (hx.integrable j)).trans (hx.2 i j hij)

omit [IsFiniteMeasure P] in
/-- The same localization sequence works. No optional-sampling assumption
about extra stopping times of the joint filtration is made. -/
theorem Preserves.stopped (h : Preserves P G F)
    {X : I → Ω → ℝ} {τ : ℕ → Ω → WithTop I}
    (hs : ∀ n, IsStoppingTime G (τ n))
    (hx : ∀ n, Martingale (stoppedProcess X (τ n)) G P) :
    (∀ n, IsStoppingTime F (τ n)) ∧ ∀ n, Martingale (stoppedProcess X (τ n)) F P :=
  ⟨fun n i => h.sub i _ (hs n i),fun n => h.martingale (hx n)⟩


variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] (H : Stops Z)

theorem Stops.usual_immersion {M : ℕ → ProbabilityMeasure (Stops.joint Z)}
    {ν : ProbabilityMeasure (Stops.joint Z)} {Q : ProbabilityMeasure Z}
    {q : I → ProbabilityMeasure ℝ} {φ : ℕ → ℕ}
    (L : ContinuousLimit q Q M ν) (hm : StrictMono φ)
    (hg : ∀ n, H.atGrid Q (M n) (φ n)) :
    Preserves (ν : Measure (Stops.joint Z)).completion
      (usual (ν : Measure (Stops.joint Z)) H.lifted)
      (usual (ν : Measure (Stops.joint Z)) H.combined) :=
  (H.raw_events L hm hg).usual_preserves

end Past
end LSV.RateControl
