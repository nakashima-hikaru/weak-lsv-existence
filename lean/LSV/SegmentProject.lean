module

public import LSV.SegmentSchedule

@[expose] public section

/-!
# §6. Law of each segment inside the final finite construction
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace LSV.Glue.Policy
variable {B E H S ι : Type*} [MeasurableSpace B] [MeasurableSpace E]
  [MeasurableSpace H] [MeasurableSpace S] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [Fintype ι] [StandardBorelSpace S] [Nonempty S]
  (p : Policy B E H S ι)

lemma filled (n : ℕ) :
    ∀ᵐ ω ∂(p.run n : Measure (Space B H S)), before p.blank n ω = ω := by
  induction n with
  | zero =>
    have ht : ∀ᵐ u ∂(p.initial : Measure H).map p.seed, erase p.blank 0 u = u := by
      have hm := measurable_filled (H := H) p.blank 0
      apply (ae_map_iff p.seed_meas.aemeasurable hm).mpr
      exact Eventually.of_forall fun a ↦ by simp [erase,seed]
    rw [run_zero]
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae ht] with ω hω
    simp only [before,hω]
  | succ n ih =>
    rw [run_succ]
    exact saved_before ih

def auxiliary (n : ℕ) : Measure (Space B H S × S) :=
  (p.run n : Measure (Space B H S)) ⊗ₘ p.kernel n (p.run n)

instance auxiliary_prob (n : ℕ) : IsProbabilityMeasure (p.auxiliary n) := by
  unfold auxiliary
  infer_instance

theorem project {n k : ℕ} (h : n < k) :
    MeasurePreserving (stepView p.blank n) (p.run k : Measure (Space B H S)) (p.auxiliary n) := by
  induction k, h using Nat.le_induction with
  | base =>
    rw [run_succ]
    exact saved_step (p.filled n)
  | succ k hk ih =>
    refine ⟨stepView_meas _ _,?_⟩
    rw [run_succ,saved_later (show n < k from hk),ih.map_eq]

lemma project_past {n k : ℕ} (h : n < k) :
    MeasurePreserving (before p.blank n) (p.run k : Measure (Space B H S))
      (p.run n : Measure (Space B H S)) :=
  (retain_old _ _).comp (p.project h)

end LSV.Glue.Policy
