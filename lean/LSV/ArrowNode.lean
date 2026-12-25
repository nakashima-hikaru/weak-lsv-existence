module

public import LSV.ArrowDistinct

@[expose] public section

/-! # Finite Volterra recursion for clock arrows
The state is an additive group (in particular, Fin (N+1)).  Differences
are used only to encode the replacement of the state: the supplied update
need not itself be additive. No sorting, measurable tie breaking, or
external pure-jump existence theorem is used.
-/
noncomputable section
open MeasureTheory
namespace LSV.Arrows
variable {E C A : Type} (τ : E → ℝ)

def before [AddCommMonoid A] (ω : Sample E) (t : ℝ) (g : E → A) : A :=
  total ω fun e ↦ if τ e < t then g e else 0

def through [AddCommMonoid A] (ω : Sample E) (t : ℝ) (g : E → A) : A :=
  total ω fun e ↦ if τ e ≤ t then g e else 0

def prior (ω : Sample E) (t : ℝ) := before τ ω t (fun _ ↦ (1 : ℕ))

theorem prior_le (ω : Sample E) (t : ℝ) : prior τ ω t ≤ ω.1 := by
  calc
    _ ≤ ∑ _ : Fin ω.1, (1:ℕ) :=
      Finset.sum_le_sum (by intro i _; simp; split <;> simp)
    _ = _ := by simp

theorem prior_lt (ω : Sample E) {t : ℝ} (i : Fin ω.1) (hi : τ (ω.2 i.val) < t) :
    prior τ ω (τ (ω.2 i.val)) < prior τ ω t := by
  unfold prior before total
  apply Finset.sum_lt_sum
  · intro j _
    by_cases h : τ (ω.2 j.val) < τ (ω.2 i.val)
    · simp [h,h.trans hi]
    · simp [h]
  · exact ⟨i, Finset.mem_univ i, by simp [hi]⟩

theorem prior_agree {ω η : Sample E} {t : ℝ} (h : Agree (fun e ↦ τ e < t) ω η) :
    prior τ ω t = prior τ η t :=
  h ℕ (fun e ↦ if τ e < t then 1 else 0) (by intro e he; simp [he])

theorem before_congr [AddCommMonoid A] {ω η : Sample E} {t : ℝ}
    {g k : E → A} (h : Agree (fun e ↦ τ e < t) ω η)
    (hg : ∀ e, τ e < t → g e = k e) : before τ ω t g = before τ η t k := by
  unfold before
  rw [h A (fun e ↦ if τ e < t then g e else 0) (by intro e he; simp [he])]
  apply congrArg (total η)
  funext e
  split <;> first | exact hg e ‹_› | rfl

theorem through_congr [AddCommMonoid A] {ω η : Sample E} {t : ℝ}
    {g k : E → A} (h : Agree (fun e ↦ τ e ≤ t) ω η)
    (hg : ∀ e, τ e ≤ t → g e = k e) : through τ ω t g = through τ η t k := by
  unfold through
  rw [h A (fun e ↦ if τ e ≤ t then g e else 0) (by intro e he; simp [he])]
  apply congrArg (total η)
  funext e
  split <;> first | exact hg e ‹_› | rfl

variable [AddCommGroup C] (act : E → C → C) (k₀ : C)

def iter : ℕ → Sample E → ℝ → C
  | 0, _, _ => k₀
  | n+1, ω, t => k₀ + before τ ω t fun e ↦
      act e (iter n ω (τ e)) - iter n ω (τ e)

theorem iter_agree (n : ℕ) {ω η : Sample E} {t : ℝ}
    (h : Agree (fun e ↦ τ e < t) ω η) :
    iter τ act k₀ n ω t = iter τ act k₀ n η t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [iter,iter]
    congr 1
    exact before_congr τ h fun e he ↦ by
      rw [ih (t := τ e) (h.mono (fun _ h' ↦ lt_trans h' he))]

theorem iterate_stable (ω : Sample E) (n : ℕ) (t : ℝ) (hn : prior τ ω t ≤ n) :
    iter τ act k₀ n ω t = iter τ act k₀ (n+1) ω t := by
  induction n generalizing t with
  | zero =>
    rw [iter, iter, eq_comm, add_eq_left]
    unfold before total
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (fun he ↦ (Nat.not_lt_zero _ ((prior_lt τ ω i he).trans_le hn)))
  | succ n ih =>
    rw [iter,iter]
    apply congrArg (k₀ + ·)
    unfold before total
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    split
    · rename_i he
      rw [ih _ (Nat.le_of_lt_succ ((prior_lt τ ω i he).trans_le hn))]
    · rfl

def left (ω : Sample E) (t : ℝ) := iter τ act k₀ (prior τ ω t) ω t

theorem left_iter (ω : Sample E) (n : ℕ) (t : ℝ) (h : prior τ ω t ≤ n) :
    left τ act k₀ ω t = iter τ act k₀ n ω t := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact ih.trans (iterate_stable τ act k₀ ω n t hn)

theorem left_agree {ω η : Sample E} {t : ℝ}
    (h : Agree (fun e ↦ τ e < t) ω η) :
    left τ act k₀ ω t = left τ act k₀ η t := by
  unfold left
  rw [prior_agree τ h,iter_agree τ act k₀ _ h]

def jump (e : E) (ω : Sample E) : C :=
  act e (left τ act k₀ ω (τ e)) - left τ act k₀ ω (τ e)

theorem jump_causal : Causal τ (jump τ act k₀) := by
  intro e ω η h
  unfold jump
  rw [left_agree τ act k₀ h]

theorem left_eq (ω : Sample E) (t : ℝ) :
    left τ act k₀ ω t = k₀ + before τ ω t (fun e ↦ jump τ act k₀ e ω) := by
  rw [left_iter τ act k₀ ω (ω.1+1) t ((prior_le τ ω t).trans (Nat.le_succ _)), iter]
  congr 1
  apply congrArg (before τ ω t)
  funext e
  unfold jump
  rw [left_iter τ act k₀ ω ω.1 (τ e) (prior_le τ ω _)]

def node (ω : Sample E) (t : ℝ) : C :=
  k₀ + through τ ω t (fun e ↦ jump τ act k₀ e ω)

theorem node_agree {ω η : Sample E} {t : ℝ}
    (h : Agree (fun e ↦ τ e ≤ t) ω η) :
    node τ act k₀ ω t = node τ act k₀ η t := by
  unfold node
  congr 1
  exact through_congr τ h fun e he ↦
    jump_causal τ act k₀ e _ _ (h.mono fun _ ha ↦ le_trans (le_of_lt ha) he)

end LSV.Arrows
