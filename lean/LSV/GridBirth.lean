module

public import LSV.GridSolver

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval
namespace LSV.BernsteinGrid
open Glue Block
variable {Z E ι : Type} [MeasurableSpace Z] [MeasurableSpace E]
  [MeasurableSpace ι] [Fintype ι] [MeasurableSingletonClass ι] {N : ℕ}

/-- Splitting with a finite marking. Zero-probability labels cause no
division in the forward construction. -/
theorem marking_mass {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {f : Ω → Node N} {l : Ω → ι} (hf : Measurable f) (hl : Measurable l) (k : Node N) :
    P.real {ω | f ω = k} = ∑ i, P.real {ω | f ω = k ∧ l ω = i} := by
  have he : {ω | f ω = k} = ⋃ i, {ω | f ω = k ∧ l ω = i} := by
    ext ω; simp
  rw [he]
  refine measureReal_iUnion_fintype ?_ (fun i ↦
    (measurableSet_eq_fun hf measurable_const).inter (measurableSet_eq_fun hl measurable_const))
  exact fun i j hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦ hij (hi.2.symm.trans hj.2)

namespace Plan
variable (A : Plan Z E ι N)

theorem current_mass {n : ℕ} (hn : n ≤ A.schedule.steps) (k : Node N) (i : ι) :
    A.ΩP.real {ω | A.policy.row n ω = (k,i)} = A.masses n (A.policy.run n) k i := by
  have hm : MeasurableSet {ω | A.birth n ω = (k,i)} :=
    (A.birth_meas n) (measurableSet_singleton _)
  exact congrArg ENNReal.toReal
    ((A.policy.full_prefix hn).measure_preimage hm.nullMeasurableSet)

theorem sum_eq {n : ℕ} (hn : n ≤ A.schedule.steps) (k : Node N) :
    ∑ i, A.masses n (A.policy.run n) k i =
      A.ΩP.real {ω | (A.policy.row n ω).1 = k} := by
  have hm : Measurable (A.policy.row n) := A.row_birth n ▸ A.birth_meas n
  rw [marking_mass A.ΩP hm.fst hm.snd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← A.current_mass hn]
  exact congrArg A.ΩP.real (Set.ext fun _ ↦ Prod.ext_iff)

theorem initial_projection : MeasurePreserving (fun ω : RunSpace Z N ↦ ω.2.1) A.ΩP
    (A.initial : Measure (Node N)) := by
  have hs : MeasurePreserving Prod.fst
      ((A.initial : Measure (Node N)).map A.policy.seed) (A.initial : Measure (Node N)) := by
    refine ⟨measurable_fst,?_⟩
    rw [Measure.map_map measurable_fst A.policy.seed_meas]
    exact Measure.map_id
  have hp := A.policy.full_prefix (Nat.zero_le _)
  rw [Glue.Policy.run_zero] at hp
  have ht : MeasurePreserving Prod.snd
      ((A.schedule.base : Measure Z).prod ((A.initial : Measure (Node N)).map A.policy.seed))
      ((A.initial : Measure (Node N)).map A.policy.seed) := measurePreserving_snd
  have h := hs.comp (ht.comp hp)
  exact h

theorem zero_match : A.Matches 0 (A.policy.run 0) := by
  intro k
  rw [A.sum_eq (Nat.zero_le _), ← A.initial_mass k]
  simp_rw [A.node_row, restart]
  exact congrArg ENNReal.toReal (A.initial_projection.measure_preimage
    (measurableSet_singleton k).nullMeasurableSet)

theorem true_inputs {n : ℕ} (hn : n ≤ A.schedule.steps)
    (h : A.Matches n (A.policy.run n)) (k : Node N) (i : ι) :
    A.ΩP.real {ω | A.policy.row n ω = (k,i)} = (A.block n).m k i := by
  rw [A.current_mass hn]
  change _ = A.startVector n (A.policy.run n) k i
  simp [startVector,h]

end Plan
end LSV.BernsteinGrid
