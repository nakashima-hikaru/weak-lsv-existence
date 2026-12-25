module

public import LSV.GridInduction

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval
namespace LSV.Glue.Policy
open Arrows BernsteinGrid BernsteinGrid.Block RateControl
variable {Z E ι : Type} [MeasurableSpace Z] [MeasurableSpace E]
  [MeasurableSpace ι] [Fintype ι] [MeasurableSingletonClass ι] {N : ℕ}
  (p : Coupler Z E ι N)

omit [Fintype ι] [MeasurableSingletonClass ι] in
lemma nested_past {n k : ℕ} (h : n ≤ k) : p.past n ≤ p.past k := by
  obtain ⟨q,hq,he⟩ := p.schedule.past _ _ h
  let r : E × Book N → E × Book N := fun y ↦ (q y.1, erase p.blank n y.2)
  have hr : Measurable r := (hq.comp measurable_fst).prodMk ((erase_meas _ _).comp measurable_snd)
  have hr' : p.observed n = r ∘ p.observed k := by
    funext x
    refine Prod.ext (he _) (Prod.ext rfl ?_)
    change (erase p.blank n x.2).2 = (erase p.blank n (erase p.blank k x.2)).2
    funext j
    by_cases hj : j < n
    · simp [erase,hj,hj.trans_le h]
    · simp [erase,hj]
  apply measurable_iff_comap_le.mp
  rw [hr']
  exact hr.comp (comap_measurable _)

def cloud (n : ℕ) (ω : RunSpace Z N) : Cloud N := (ω.2.2 n).1

theorem cloud_meas (n : ℕ) :
    Measurable (cloud (Z:=Z) (N:=N) n) :=
  (Branch.selected_meas n).fst

omit [Fintype ι] [MeasurableSingletonClass ι] in
theorem previous_cloud {n k : ℕ} (h : n < k) :
    Measurable[p.past k] (cloud (Z:=Z) (N:=N) n) := by
  have he : cloud (Z:=Z) (N:=N) n = fun ω ↦ ((p.observed k ω).2.2 n).1 := by
    funext ω
    simp [cloud,observed,stepView,view,before,erase,h]
  rw [he]
  exact ((measurable_pi_apply _).comp (comap_measurable (p.observed k)).snd.snd).fst

@[instance_reducible] def incoming (n : ℕ) (t : ℝ) : MeasurableSpace (RunSpace Z N) :=
  MeasurableSpace.comap (cloud n) (history Prod.fst t)

theorem incoming_le (n : ℕ) (t : ℝ) :
    incoming (Z:=Z) (N:=N) n t ≤ (inferInstance : MeasurableSpace (RunSpace Z N)) :=
  measurable_iff_comap_le.mp ((cloud_meas n).mono le_rfl ((history Prod.fst).le t))

omit [Fintype ι] [MeasurableSingletonClass ι] in
theorem earlier {n k : ℕ} (h : n < k) (t : ℝ) :
    incoming (Z:=Z) (N:=N) n t ≤ p.past k :=
  measurable_iff_comap_le.mp ((p.previous_cloud h).mono le_rfl ((history Prod.fst).le t))

omit [MeasurableSpace Z] in
theorem incoming_mono (n : ℕ) : Monotone (incoming (Z:=Z) (N:=N) n) :=
  fun _ _ h ↦ MeasurableSpace.comap_mono ((history Prod.fst).mono h)

end LSV.Glue.Policy
