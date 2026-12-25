module

public import Lane_RateUI.PolicyLink

@[expose] public section

/-! §6 segment selector for the predictable (s,b] convention.
The time zero observation belongs to segment zero. Clamping to [0,1]
only affects the extension outside the integration interval. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.BernsteinGrid
namespace Dyadic

abbrev Cell (n : ℕ) := Fin (2^(n+1))

def first (n : ℕ) : Cell n := ⟨0,by positivity⟩

lemma boundary_zero (n : ℕ) : boundary n 0 = 0 := by
  apply Subtype.ext
  rw [boundary_val (Nat.zero_le _),Nat.cast_zero,zero_mul]
  rfl

def which (n : ℕ) (t : I) : Cell n :=
  if h : 0 < t then ⟨(existing n h).choose,(existing n h).choose_spec.1⟩ else first n

lemma which_zero (n : ℕ) : which n 0 = first n := by simp [which]

lemma which_in (n : ℕ) {t : I} (ht : 0 < t) :
    t ∈ Ioc (boundary n (which n t)) (boundary n ((which n t).val+1)) := by
  rw [which,dite_eq_left ht]
  exact (cell_iff (existing n ht).choose_spec.1 t).mpr (existing n ht).choose_spec.2

lemma which_eq {n : ℕ} (k : Cell n) {t : I}
    (ht : t ∈ Ioc (boundary n k) (boundary n (k.val+1))) : which n t = k := by
  have hp : 0 < t := lt_of_le_of_lt bot_le ht.1
  apply Fin.ext
  exact unique ((cell_iff (which n t).isLt t).mp (which_in n hp)) ((cell_iff k.isLt t).mp ht)

lemma which_iff {n : ℕ} (k : Cell n) (t : I) : which n t = k ↔
    (t = 0 ∧ first n = k) ∨ t ∈ Ioc (boundary n k) (boundary n (k.val+1)) := by
  constructor
  · intro he
    rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht | ht
    · exact Or.inl ⟨ht.symm,by rwa [←ht,which_zero] at he⟩
    · subst k
      exact Or.inr (which_in n ht)
  · rintro (⟨rfl,rfl⟩ | ht)
    · exact which_zero n
    · exact which_eq k ht

lemma which_meas (n : ℕ) : Measurable (which n) := by
  apply measurable_to_countable'
  intro k
  have he : which n ⁻¹' {k} =
      ({0} ∩ {_t : I | first n = k}) ∪ Ioc (boundary n k) (boundary n (k.val+1)) :=
    Set.ext (fun t => which_iff k t)
  rw [he]
  exact ((measurableSet_singleton _).inter (by by_cases h : first n = k <;> simp [h])).union measurableSet_Ioc

lemma which_closed (n : ℕ) (t : I) :
    t ∈ Icc (boundary n (which n t)) (boundary n ((which n t).val+1)) := by
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht | ht
  · rw [←ht,which_zero]
    exact ⟨(boundary_zero n).le,bot_le⟩
  · exact Ioc_subset_Icc_self (which_in n ht)

end Dyadic

open LSV.RateControl.Dyadic

structure Pieces (R : Reference) (n : ℕ) where
  segment : Cell n → Block (Fin ((n+1)^2)) (degree n)
  price : ∀ k, (segment k).q = R.q
  flux : ∀ k, (segment k).L = R.L
  left : ∀ k, (segment k).s = boundary n k
  right : ∀ k, (segment k).b = boundary n (k.val + 1)
  labels : ∀ k, (segment k).v = Dyadic.labels n

namespace Pieces

variable {R : Reference} {n : ℕ} (L : Pieces R n)

def grid : Grid R n (Cell n) where
  segment := L.segment
  price := L.price
  flux := L.flux
  pick t := which n (time t)
  measurable := (which_meas n).comp time_meas
  covers := by
    intro t ht
    let x : I := ⟨t,ht⟩
    rw [L.left,L.right,show time t = x from time_coe x]
    exact which_closed n x

theorem grid_at (t : I) : L.grid.block t = L.segment (which n t) := by
  change L.segment (which n (time t)) = _
  rw [time_coe]

theorem grid_on (k : Cell n) {t : I}
    (ht : t ∈ Ioc (boundary n k) (boundary n (k.val+1))) :
    L.grid.block t = L.segment k := by rw [L.grid_at,which_eq k ht]

theorem grid_zero : L.grid.block 0 = L.segment (first n) := by
  have he := L.grid_at 0
  rw [which_zero] at he
  exact he

lemma time_mem (t : I) :
    (t:ℝ) ∈ Icc (L.segment (which n t)).s (L.segment (which n t)).b := by
  rw [L.left,L.right]
  exact which_closed n t

end Pieces
end LSV.RateControl
