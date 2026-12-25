module

public import LSV.SegmentTape

@[expose] public section

/-!
# §6. Projective identities for the finite chronology

No projective limit theorem is needed: only the law after finitely many
appends is used. The finite induction works for adaptively chosen kernels.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace LSV.Glue
variable {B H S : Type*} [MeasurableSpace B] [MeasurableSpace H] [MeasurableSpace S]
    {P : Measure (Space B H S)} [IsProbabilityMeasure P]
    {κ : Kernel (Space B H S) S} [IsMarkovKernel κ] {d : S} {n k : ℕ}

def saved (P : Measure (Space B H S)) (κ : Kernel (Space B H S) S) (n : ℕ) :=
  (P ⊗ₘ κ).map (write n)

instance saved_prob (P : Measure (Space B H S)) [IsProbabilityMeasure P]
    (κ : Kernel (Space B H S) S) [IsMarkovKernel κ] (n : ℕ) :
    IsProbabilityMeasure (saved P κ n) := by unfold saved; infer_instance

lemma save_preserving (P : Measure (Space B H S)) (κ : Kernel (Space B H S) S) (n : ℕ) :
    MeasurePreserving (write n) (P ⊗ₘ κ) (saved P κ n) :=
  ⟨write_meas _, rfl⟩

lemma saved_base :
    (saved P κ n).map Prod.fst = P.map Prod.fst := by
  unfold saved
  rw [Measure.map_map measurable_fst (write_meas _)]
  change (P ⊗ₘ κ).map ((Prod.fst : Space B H S → B) ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_fst measurable_fst, (retain_old P κ).map_eq]

lemma measurable_filled [MeasurableSingletonClass S] (d : S) (n : ℕ) :
    MeasurableSet {u : Tape H S | erase d n u = u} := by
  have h : {u : Tape H S | erase d n u = u} =
      ⋂ k : ℕ, ⋂ (_ : n ≤ k), {u : Tape H S | u.2 k = d} := by
    ext u
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro he k hk
      have hu := congrArg (fun v : Tape H S ↦ v.2 k) he
      simpa [erase,not_lt.mpr hk] using hu.symm
    · intro he
      change (u.1,fun k ↦ if k < n then u.2 k else d) = (u.1,u.2)
      congr 1
      funext k
      split
      · rfl
      · exact (he k (by omega)).symm
  rw [h]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ ?_
  have hm : Measurable (fun u : Tape H S ↦ u.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  exact hm (measurableSet_singleton d)

lemma saved_before [MeasurableSingletonClass S] (h : ∀ᵐ ω ∂P, before d n ω = ω) :
    ∀ᵐ ω ∂saved P κ n, before d (n+1) ω = ω := by
  have he : ∀ᵐ p ∂(P ⊗ₘ κ), before d (n+1) (write n p) = write n p := by
    filter_upwards [(retain_old P κ).quasiMeasurePreserving.ae h] with p hp
    rw [before_write d n p.1 p.2, hp]
  have hm : MeasurableSet {ω : Space B H S | before d (n+1) ω = ω} := by
    have hh : MeasurableSet {ω : Space B H S | erase d (n+1) ω.2 = ω.2} :=
      measurable_snd (measurable_filled (H := H) d (n+1))
    convert hh using 1
    ext ω
    simp [before,Prod.ext_iff]
  exact (ae_map_iff (write_meas n).aemeasurable hm).mpr he

lemma saved_step (h : ∀ᵐ ω ∂P, before d n ω = ω) :
    MeasurePreserving (stepView d n) (saved P κ n) (P ⊗ₘ κ) := by
  refine ⟨stepView_meas d n, ?_⟩
  unfold saved
  rw [Measure.map_map (stepView_meas _ _) (write_meas _)]
  have he : stepView d n ∘ write n =ᵐ[P ⊗ₘ κ] id := by
    filter_upwards [(retain_old P κ).quasiMeasurePreserving.ae h] with p hp
    rw [Function.comp_apply, view_write d n p.1 p.2, hp]
    rfl
  rw [Measure.map_congr he, Measure.map_id]

lemma saved_later (h : n < k) :
    (saved P κ k).map (stepView d n) = P.map (stepView d n) := by
  unfold saved
  rw [Measure.map_map (stepView_meas _ _) (write_meas _)]
  have he : stepView d n ∘ write k =
      stepView d n ∘ (Prod.fst : Space B H S × S → Space B H S) :=
    funext fun p ↦ view_later d h p.1 p.2
  rw [he, ← Measure.map_map (stepView_meas _ _) measurable_fst, (retain_old P κ).map_eq]

end LSV.Glue
