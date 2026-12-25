module

public import LSV.SegmentSchedule

@[expose] public section

/-!
# §6. Freshness of every next base increment

At stage k all increments n ≥ k remain independent of the full segment
tape together with the base past available at n. This is stronger than
checking only that the base marginal has not changed.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace LSV.Glue

lemma indep_push {Ω Γ E F : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    [MeasurableSpace E] [MeasurableSpace F] {P : Measure Ω}
    {z : Ω → Γ} {X : Γ → E} {Y : Γ → F} (hz : Measurable z)
    (hX : Measurable X) (hY : Measurable Y)
    (h : IndepFun (X ∘ z) (Y ∘ z) P) :
    IndepFun X Y (P.map z) := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro A B hA hB
  rw [Measure.map_apply hz ((hX hA).inter (hY hB)), preimage_inter,
    Measure.map_apply hz (hX hA), Measure.map_apply hz (hY hB)]
  exact h.measure_inter_preimage_eq_mul A B hA hB

namespace Policy
variable {B E H S ι : Type*} [MeasurableSpace B] [MeasurableSpace E]
  [MeasurableSpace H] [MeasurableSpace S] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [Fintype ι] [StandardBorelSpace S] [Nonempty S]
  (p : Policy B E H S ι)

lemma initial_fresh {n : ℕ} (hn : n < p.schedule.steps) :
    IndepFun (p.view n) (p.Z n) (p.run 0 : Measure (Space B H S)) := by
  let ν := (p.initial : Measure H).map p.seed
  have h := future_indep (κ := Kernel.const B ν) (L := Kernel.const E ν)
    (p.schedule.history_meas n) (p.schedule.shock_meas n) (p.schedule.independent n hn)
    (fun _ ↦ rfl)
  rw [Measure.compProd_const] at h
  rw [run_zero]
  exact h

omit [MeasurableSingletonClass ι] [Fintype ι] [StandardBorelSpace S] [Nonempty S] in
lemma earlier_label {n k : ℕ} (hk : k ≤ n) :
    ∃ l : E × Tape H S → ι, Measurable l ∧
      ∀ ω, p.label k (p.view k ω) = l (p.view n ω) := by
  obtain ⟨r,hr,he⟩ := p.schedule.past k n hk
  refine ⟨fun z ↦ p.label k (r z.1,z.2),
    (p.label_meas k).comp ((hr.comp measurable_fst).prodMk measurable_snd), ?_⟩
  intro ω
  simp [view, he]

omit [MeasurableSingletonClass ι] [Fintype ι] [StandardBorelSpace S] [Nonempty S] in
lemma earlier_shock {n k : ℕ} (hk : k < n) :
    ∃ z : E × Tape H S → ℝ, Measurable z ∧ ∀ ω, p.Z k ω = z (p.view n ω) := by
  obtain ⟨r,hr,he⟩ := p.schedule.known k n hk
  exact ⟨r ∘ Prod.fst,hr.comp measurable_fst,fun ω ↦ he ω.1⟩

theorem fresh {n k : ℕ} (hn : n < p.schedule.steps) (hk : k ≤ n) :
    IndepFun (p.view n) (p.Z n) (p.run k : Measure (Space B H S)) := by
  induction k with
  | zero => exact p.initial_fresh hn
  | succ k ih =>
    obtain ⟨l,hl,eL⟩ := p.earlier_label (Nat.le_of_succ_le hk)
    obtain ⟨z,hz,eZ⟩ := p.earlier_shock (show k < n from hk)
    have h := after_append (p.solve k (p.run k)) (p.view_meas n) (p.Z_meas n)
      (ih (Nat.le_of_succ_le hk)) ((p.label_meas k).comp (p.view_meas k)) (p.Z_meas k)
      hl hz eL eZ
    let g := fun a : (E × Tape H S) × S ↦ (a.1.1,put k a.1.2 a.2)
    have hg : Measurable g := (measurable_fst.comp measurable_fst).prodMk
      ((put_meas _).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    rw [run_succ]
    exact indep_push (write_meas k) (p.view_meas n) (p.Z_meas n) (h.comp hg measurable_id)

end Policy
end LSV.Glue
