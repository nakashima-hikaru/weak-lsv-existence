module

public import Lane_RateUI.EventCriterion

@[expose] public section

/-! §7. Complete with respect to the *terminal joint* measure, not the
trimmed measure on each past.  The underlying type is mathlib's actual
completed probability space. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

namespace Past

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {G F : Filtration I m}

/-- The canonical identification does not throw away non-Borel null sets
when passing to the new ambient space. -/
def forget (P : Measure Ω) : NullMeasurableSpace Ω P → Ω := fun x => x

lemma forget_preserving (P : Measure Ω) : MeasurePreserving (forget P) P.completion P := by
  have hm : Measurable (forget P) := fun _ h => h.nullMeasurableSet
  refine ⟨hm,?_⟩
  ext A hA
  rw [Measure.map_apply hm hA]
  rfl

lemma completion_probability (P : Measure Ω) [IsProbabilityMeasure P] :
    IsProbabilityMeasure P.completion := ⟨measure_univ (μ:=P)⟩

lemma completion_finite (P : Measure Ω) [IsFiniteMeasure P] :
    IsFiniteMeasure P.completion := ⟨measure_lt_top P univ⟩

def fill (P : Measure Ω) (G : Filtration I m) :
    Filtration I (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) where
  seq t := eventuallyMeasurableSpace (G t) (ae P)
  mono' := by
    intro s t h
    rintro A ⟨B,hB,he⟩
    exact ⟨B,G.mono h B hB,he⟩
  le' t := by
    rintro A ⟨B,hB,he⟩
    exact ⟨B,G.le t B hB,he⟩

lemma fill_mono (P : Measure Ω) (h : G ≤ F) : fill P G ≤ fill P F := by
  intro t
  rintro A ⟨B,hB,he⟩
  exact ⟨B,h t B hB,he⟩

lemma fill_past (P : Measure Ω) (G : Filtration I m) (t : I) :
    Measurable[fill P G t,G t] (forget P) := fun A hA => ⟨A,hA,.rfl⟩

lemma fill_complete (P : Measure Ω) (G : Filtration I m) :
    (fill P G).IsComplete P.completion := by
  constructor
  intro A ha t
  exact ⟨∅,@MeasurableSet.empty Ω (G t),ae_eq_empty.mpr (show P (A : Set Ω) = 0 from ha)⟩

omit [IsFiniteMeasure P] in
lemma fill_set {f : Ω → ℝ} (hf : Integrable f P) {B : Set Ω} (hB : MeasurableSet B)
    {A : Set (NullMeasurableSpace Ω P)} (he : A =ᵐ[P.completion] (forget P ⁻¹' B)) :
    (∫ ω in A, f (forget P ω) ∂P.completion) = ∫ ω in B, f ω ∂P := by
  have hp := forget_preserving P
  rw [setIntegral_congr_set he, ← setIntegral_map hB _ hp.measurable.aemeasurable,
    hp.map_eq]
  rw [hp.map_eq]
  exact hf.aestronglyMeasurable

theorem Events.fill (h : Events P G F) :
    Events P.completion (fill P G) (fill P F) := by
  refine ⟨fill_mono P h.sub,?_⟩
  rintro t A ⟨A₀,hA,ha⟩
  obtain ⟨y,hy,hi,hp⟩ := h.proj t A₀ hA
  have hz := forget_preserving P
  refine ⟨y ∘ forget P,hy.comp_measurable (fill_past P G t),
    (hz.integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
  rintro B ⟨B₀,hB,hb⟩
  have ha' : A =ᵐ[P.completion] (forget P ⁻¹' A₀) := ha
  have hb' : B =ᵐ[P.completion] (forget P ⁻¹' B₀) := hb
  have hc : oneA A =ᵐ[P.completion] (oneA A₀ ∘ forget P) := by
    filter_upwards [ha'] with x hx
    change (x ∈ A) ↔ (forget P x ∈ A₀) at hx
    change oneA A x = oneA (A₀ : Set Ω) (forget P x)
    by_cases hx' : x ∈ A
    · exact (indicator_of_mem hx' _).trans (indicator_of_mem (hx.mp hx') (fun _ => (1:ℝ))).symm
    · exact (indicator_of_notMem hx' _).trans (indicator_of_notMem (mt hx.mpr hx') (fun _ => (1:ℝ))).symm
  change (∫ x in B, y (forget P x) ∂P.completion) = _
  rw [fill_set hi (G.le 1 _ hB) hb',hp B₀ hB,integral_congr_ae (ae_restrict_of_ae hc)]
  exact (fill_set (one_int (F.le t _ hA)) (G.le 1 _ hB) hb').symm

end Past
end LSV.RateControl
