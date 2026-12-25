module

public import LSV.SegmentProject
public import LSV.SegmentFresh
public import LSV.SegmentPull
public import LSV.NormalOneSegment

@[expose] public section

/-!
# §6. Entire finite chronology: the conditional identities on the final law

The full segment history is projected from a single law p.run N. The
conditional segment test can be any integrable Borel test of the segment
path and the terminal mark. In particular, it need not ignore the mark.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval
namespace LSV.Glue.Policy
open TerminalLaw NormalStep
variable {B E H S ι : Type*} [MeasurableSpace B] [MeasurableSpace E]
  [MeasurableSpace H] [MeasurableSpace S] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [Fintype ι] [StandardBorelSpace S] [Nonempty S]
  (p : Policy B E H S ι)

/-- Full joint law of the base, initial node and all segments. -/
def full : Measure (Space B H S) := p.run p.schedule.steps
instance full_prob : IsProbabilityMeasure p.full := by unfold full; infer_instance

/-- Past observable and its sigma algebra at a mesh boundary. -/
def observed (n : ℕ) : Space B H S → E × Tape H S :=
  (p.view n ∘ Prod.fst) ∘ stepView p.blank n

@[instance_reducible] def past (n : ℕ) : MeasurableSpace (Space B H S) :=
  MeasurableSpace.comap (p.observed n) inferInstance

def row (n : ℕ) := p.label n ∘ p.observed n

def family (n : ℕ) := p.solve n (p.run n)

def observedPair (n : ℕ) (z : Space B H S × S) :=
  (mark (p.family n) (p.label n ∘ p.view n) (p.Z n) z.1,z.2)

def increment (n : ℕ) (ω : Space B H S) :=
  (p.observedPair n (stepView p.blank n ω)).1

def error (n : ℕ) (Δ : ℝ) : Space B H S → ℝ :=
  (deviation (p.family n) (p.label n ∘ p.view n) (p.Z n) Δ ∘ Prod.fst) ∘ stepView p.blank n

lemma error_eq (n : ℕ) (Δ : ℝ) (ω : Space B H S) :
    p.error n Δ ω = (√Δ * p.Z n ω - p.increment n ω)^2 := rfl

lemma projects {n : ℕ} (hn : n < p.schedule.steps) :
    MeasurePreserving (stepView p.blank n) p.full
      ((p.run n : Measure (Space B H S)) ⊗ₘ
        append (p.family n) ((p.label_meas n).comp (p.view_meas n)) (p.Z_meas n)) :=
  p.project hn

theorem segment {n : ℕ} (hn : n < p.schedule.steps)
    {ψ : ℝ × S → ℝ} (hψ : Measurable ψ)
    (hI : ∀ i, Integrable ψ (p.family n i : Measure (ℝ × S))) :
    let f := fun ω : Space B H S ↦ ψ (p.increment n ω,ω.2.2 n)
    Integrable f p.full ∧ p.full[f | p.past n] =ᵐ[p.full]
      (fun ω ↦ ∫ a, ψ a ∂(p.family n (p.row n ω) : Measure (ℝ × S))) := by
  have h := conditional_rowLaw (p.family n) (p.label_meas n) (p.view_meas n)
    (p.run_normal hn) (p.fresh hn le_rfl) hψ hI
  have hp := conditional_pull (f := ψ ∘ p.observedPair n)
    (c := fun i ↦ ∫ a, ψ a ∂(p.family n i : Measure (ℝ × S)))
    ((p.view_meas n).comp measurable_fst) (p.label_meas n) (p.projects hn) h
  exact hp

theorem coupling {n : ℕ} (hn : n < p.schedule.steps) {Δ : ℝ} (hΔ : 0 < Δ)
    {μ : ι → ProbabilityMeasure ℝ}
    (hm : ∀ i, MeasurePreserving (fun z ↦ z / √Δ)
      (terminal (p.family n) i : Measure ℝ) (μ i : Measure ℝ))
    (h2 : ∀ i, unitSecond (μ i)) :
    Integrable (p.error n Δ) p.full ∧ p.full[p.error n Δ | p.past n] =ᵐ[p.full]
      (fun ω ↦ Δ * cost (μ (p.row n ω))) := by
  have h := conditional_error (p.label_meas n) (p.view_meas n)
    (p.run_normal hn) (p.fresh hn le_rfl) hΔ hm h2
  have hp := conditional_pull
    (f := deviation (p.family n) (p.label n ∘ p.view n) (p.Z n) Δ ∘ Prod.fst (β := S))
    (c := fun i ↦ Δ * cost (μ i))
    ((p.view_meas n).comp measurable_fst) (p.label_meas n) (p.projects hn) h
  exact hp

end LSV.Glue.Policy
