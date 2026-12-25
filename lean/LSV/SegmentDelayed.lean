module

public import LSV.SegmentInfo

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval
namespace LSV.Glue.Policy
open Arrows BernsteinGrid BernsteinGrid.Block RateControl
variable {Z E ι : Type} [MeasurableSpace Z] [MeasurableSpace E]
  [MeasurableSpace ι] [Fintype ι] [MeasurableSingletonClass ι] {N : ℕ}
  (p : Coupler Z E ι N)

/-! The tape is hidden to the right of each completed segment. At
the left endpoint of a new segment, not even its empty initial cloud
is revealed; only after the endpoint are observed arrows added. -/

variable (d : ℕ → I)

@[instance_reducible] def archive (t : I) : MeasurableSpace (RunSpace Z N) :=
  ⨆ n : ℕ, ⨆ (_ : n ≤ p.schedule.steps), ⨆ (_ : d n ≤ t), p.past n

@[instance_reducible] def arriving (t : I) : MeasurableSpace (RunSpace Z N) :=
  ⨆ n : ℕ, ⨆ (_ : n < p.schedule.steps), ⨆ (_ : d n < t), incoming n (t:ℝ)

def delayed : Filtration I (inferInstance : MeasurableSpace (RunSpace Z N)) where
  seq t := p.archive d t ⊔ p.arriving d t
  mono' s t hst := by
    refine sup_le_sup ?_ ?_
    · refine iSup_le fun n ↦ iSup_le fun hn ↦ iSup_le fun h ↦ ?_
      exact le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le (h.trans hst) le_rfl))
    · refine iSup_le fun n ↦ iSup_le fun hn ↦ iSup_le fun h ↦ ?_
      exact le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le (h.trans_le hst)
        (incoming_mono n hst)))
  le' t := by
    refine sup_le ?_ ?_
    · exact iSup_le fun n ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ Branch.past_le p n
    · exact iSup_le fun n ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ incoming_le n t

omit [Fintype ι] [MeasurableSingletonClass ι] in
lemma past_in {n : ℕ} (hn : n ≤ p.schedule.steps) {t : I} (ht : d n ≤ t) :
    p.past n ≤ p.delayed d t :=
  le_sup_of_le_left (le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le ht le_rfl)))

omit [Fintype ι] [MeasurableSingletonClass ι] in
lemma current_in {n : ℕ} (hn : n < p.schedule.steps) {t : I} (ht : d n < t) :
    incoming (Z:=Z) (N:=N) n (t:ℝ) ≤ p.delayed d t :=
  le_sup_of_le_right (le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le ht le_rfl)))

variable {d} (hs : ∀ i j, i < j → j ≤ p.schedule.steps → d i < d j)
include hs

omit [Fintype ι] [MeasurableSingletonClass ι] in
theorem exact_grid {n : ℕ} (hn : n ≤ p.schedule.steps) :
    p.delayed d (d n) = p.past n := by
  refine le_antisymm (sup_le ?_ ?_) (p.past_in d hn le_rfl)
  · refine iSup_le fun l ↦ iSup_le fun hl ↦ iSup_le fun h ↦ p.nested_past ?_
    exact le_of_not_gt (fun he ↦ (hs _ _ he hl).not_ge h)
  · refine iSup_le fun l ↦ iSup_le fun hl ↦ iSup_le fun h ↦ p.earlier ?_ _
    rcases lt_trichotomy l n with he|he|he
    · exact he
    · subst l;exact (lt_irrefl _ h).elim
    · exact (hs _ _ he hl.le).not_gt h |>.elim

omit [Fintype ι] [MeasurableSingletonClass ι] in
theorem not_ahead {n : ℕ} (_hn : n < p.schedule.steps) {t : I} (ht : t < d (n+1)) :
    p.delayed d t ≤ p.past n ⊔ incoming n (t:ℝ) := by
  refine sup_le ?_ ?_
  · refine iSup_le fun l ↦ iSup_le fun hl ↦ iSup_le fun h ↦
      le_sup_of_le_left (p.nested_past ?_)
    by_contra! he
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt he) with h'|h'
    · subst l;exact ht.not_ge h
    · exact (hs _ _ h' hl).not_ge (h.trans ht.le)
  · refine iSup_le fun l ↦ iSup_le fun hl ↦ iSup_le fun h ↦ ?_
    rcases lt_trichotomy l n with he|he|he
    · exact le_sup_of_le_left (p.earlier he _)
    · subst l;exact le_sup_right
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt he) with h'|h'
      · subst l;exact (ht.not_ge h.le).elim
      · exact ((hs _ _ h' hl.le).not_ge (h.le.trans ht.le)).elim

end LSV.Glue.Policy
