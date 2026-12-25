module

public import LSV.SegmentConditional

@[expose] public section

/-! # §6. A common space for all finite prefixes of a chain -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace LSV.Glue

variable {Ω B H S : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace H] [MeasurableSpace S]

/-- Storage of the initial node and a sequence of segments.
Only a finite prefix is filled. -/
abbrev Tape (H S : Type*) := H × (ℕ → S)
abbrev Space (B H S : Type*) := B × Tape H S

def erase (d : S) (n : ℕ) (u : Tape H S) : Tape H S :=
  (u.1, fun k ↦ if k < n then u.2 k else d)

def put (n : ℕ) (u : Tape H S) (s : S) : Tape H S :=
  (u.1, fun k ↦ if k = n then s else u.2 k)

def before (d : S) (n : ℕ) (ω : Space B H S) : Space B H S :=
  (ω.1, erase d n ω.2)

def write (n : ℕ) (p : Space B H S × S) : Space B H S :=
  (p.1.1, put n p.1.2 p.2)

def stepView (d : S) (n : ℕ) (ω : Space B H S) : Space B H S × S :=
  (before d n ω, ω.2.2 n)

lemma erase_meas (d : S) (n : ℕ) : Measurable (erase (H := H) d n) := by
  refine measurable_fst.prodMk (Measurable.of_eval fun k ↦ ?_)
  by_cases h : k < n
  · simpa [h,Function.comp_def] using ((measurable_pi_apply k).comp
      (measurable_snd (α := H) (β := ℕ → S)))
  · simp [h]

lemma put_meas (n : ℕ) : Measurable (fun p : Tape H S × S ↦ put n p.1 p.2) := by
  refine (measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval fun k ↦ ?_)
  by_cases h : k = n
  · simpa [h] using (measurable_snd (α := Tape H S) (β := S))
  · simpa [h,Function.comp_def] using ((measurable_pi_apply k).comp
      ((measurable_snd (α := H) (β := ℕ → S)).comp (measurable_fst (β := S))))

lemma before_meas (d : S) (n : ℕ) : Measurable (before (B := B) (H := H) d n) :=
  measurable_fst.prodMk ((erase_meas _ _).comp measurable_snd)

lemma write_meas (n : ℕ) : Measurable (write (B := B) (H := H) (S := S) n) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((put_meas _).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

lemma stepView_meas (d : S) (n : ℕ) :
    Measurable (stepView (B := B) (H := H) d n) :=
  (before_meas d n).prodMk ((measurable_pi_apply n).comp
    (measurable_snd.comp measurable_snd))

omit [MeasurableSpace H] [MeasurableSpace S] in
lemma erase_put (d : S) (n : ℕ) (u : Tape H S) (s : S) :
    erase d n (put n u s) = erase d n u := by
  simp only [erase,put]
  congr 1
  funext k
  by_cases h : k < n
  · simp [h,h.ne]
  · simp [h]

omit [MeasurableSpace H] [MeasurableSpace S] in
lemma erase_next (d : S) (n : ℕ) (u : Tape H S) (s : S) :
    erase d (n+1) (put n u s) = put n (erase d n u) s := by
  simp only [erase,put]
  congr 1
  funext k
  by_cases h : k = n
  · simp [h]
  · simp [h, show k < n+1 ↔ k < n by omega]

omit [MeasurableSpace B] in
omit [MeasurableSpace H] [MeasurableSpace S] in
lemma view_write (d : S) (n : ℕ) (ω : Space B H S) (s : S) :
    stepView d n (write n (ω,s)) = (before d n ω,s) := by
  simp only [stepView,write,before,erase_put]
  simp [put]

omit [MeasurableSpace B] in
omit [MeasurableSpace H] [MeasurableSpace S] in
lemma before_write (d : S) (n : ℕ) (ω : Space B H S) (s : S) :
    before d (n+1) (write n (ω,s)) = write n (before d n ω,s) := by
  simp [before,write,erase_next]

omit [MeasurableSpace B] [MeasurableSpace H] [MeasurableSpace S] in
lemma view_later (d : S) {n k : ℕ} (h : n < k) (ω : Space B H S) (s : S) :
    stepView d n (write k (ω,s)) = stepView d n ω := by
  have he : erase d n (put k ω.2 s) = erase d n ω.2 := by
    simp only [erase,put]
    congr 1
    funext i
    by_cases hi : i < n
    · simp [hi, (hi.trans h).ne]
    · simp [hi]
  simp only [stepView,write,before,he]
  simp [put,h.ne]

end LSV.Glue
