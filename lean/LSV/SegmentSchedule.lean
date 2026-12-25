module

public import LSV.SegmentSave

@[expose] public section

/-!
# §6. Chronological segment laws on a common space

No measurability in the current law is required of the finite forward
solver. On each step it may choose the entire collection of conditional
segment laws from the actual previous joint masses.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace LSV.Glue
open TerminalLaw

structure Schedule (B E : Type*) [MeasurableSpace B] [MeasurableSpace E] where
  base : ProbabilityMeasure B
  steps : ℕ
  history : ℕ → B → E
  shock : ℕ → B → ℝ
  history_meas : ∀ n, Measurable (history n)
  shock_meas : ∀ n, Measurable (shock n)
  normal_law : ∀ n < steps,
    MeasurePreserving (shock n) (base : Measure B) (normal : Measure ℝ)
  independent : ∀ n < steps, IndepFun (history n) (shock n) (base : Measure B)
  past : ∀ k n, k ≤ n → ∃ p : E → E, Measurable p ∧ ∀ b, history k b = p (history n b)
  known : ∀ k n, k < n → ∃ z : E → ℝ, Measurable z ∧ ∀ b, shock k b = z (history n b)

variable {B E H S ι : Type*} [MeasurableSpace B] [MeasurableSpace E]
  [MeasurableSpace H] [MeasurableSpace S] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [Fintype ι] [StandardBorelSpace S] [Nonempty S]

structure Policy (B E H S ι : Type*) [MeasurableSpace B] [MeasurableSpace E]
    [MeasurableSpace H] [MeasurableSpace S] [MeasurableSpace ι] where
  schedule : Schedule B E
  blank : S
  initial : ProbabilityMeasure H
  label : ℕ → E × Tape H S → ι
  label_meas : ∀ n, Measurable (label n)
  solve : ℕ → ProbabilityMeasure (Space B H S) → ι → ProbabilityMeasure (ℝ × S)

namespace Policy

variable (p : Policy B E H S ι)

def view (n : ℕ) (ω : Space B H S) : E × Tape H S :=
  (p.schedule.history n ω.1, ω.2)

def Z (n : ℕ) (ω : Space B H S) := p.schedule.shock n ω.1

omit [MeasurableSingletonClass ι] [Fintype ι] [StandardBorelSpace S] [Nonempty S] in
lemma view_meas (n : ℕ) : Measurable (p.view n) :=
  ((p.schedule.history_meas n).comp measurable_fst).prodMk measurable_snd

omit [MeasurableSingletonClass ι] [Fintype ι] [StandardBorelSpace S] [Nonempty S] in
lemma Z_meas (n : ℕ) : Measurable (p.Z n) :=
  (p.schedule.shock_meas n).comp measurable_fst

def kernel (n : ℕ) (P : ProbabilityMeasure (Space B H S)) : Kernel (Space B H S) S :=
  append (p.solve n P) ((p.label_meas n).comp (p.view_meas n)) (p.Z_meas n)

instance kernel_markov (n : ℕ) (P : ProbabilityMeasure (Space B H S)) :
    IsMarkovKernel (p.kernel n P) := by unfold kernel; infer_instance

def seed (a : H) : Tape H S := (a, fun _ ↦ p.blank)

omit [MeasurableSingletonClass ι] [Fintype ι] [StandardBorelSpace S] [Nonempty S] in
lemma seed_meas : Measurable p.seed :=
  measurable_id'.prodMk measurable_const

def first : ProbabilityMeasure (Space B H S) :=
  ⟨(p.schedule.base : Measure B).prod ((p.initial : Measure H).map p.seed),inferInstance⟩

def step (n : ℕ) (P : ProbabilityMeasure (Space B H S)) : ProbabilityMeasure (Space B H S) :=
  ⟨saved (P : Measure (Space B H S)) (p.kernel n P) n,inferInstance⟩

def run : ℕ → ProbabilityMeasure (Space B H S) := Nat.rec p.first p.step

@[simp] lemma run_zero : (p.run 0 : Measure (Space B H S)) =
    (p.schedule.base : Measure B).prod ((p.initial : Measure H).map p.seed) := rfl

@[simp] lemma run_succ (n : ℕ) : (p.run (n+1) : Measure (Space B H S)) =
    saved (p.run n) (p.kernel n (p.run n)) n := rfl

lemma run_base (n : ℕ) :
    MeasurePreserving Prod.fst (p.run n : Measure (Space B H S)) (p.schedule.base : Measure B) := by
  induction n with
  | zero =>
    exact measurePreserving_fst (μ := (p.schedule.base : Measure B)) (ν := (p.initial : Measure H).map p.seed)
  | succ n ih => exact ⟨measurable_fst, by rw [run_succ,saved_base,ih.map_eq]⟩

lemma run_normal {n : ℕ} (hn : n < p.schedule.steps) :
    MeasurePreserving (p.Z n) (p.run n : Measure (Space B H S)) (normal : Measure ℝ) :=
  (p.schedule.normal_law n hn).comp (p.run_base n)

end Policy
end LSV.Glue
