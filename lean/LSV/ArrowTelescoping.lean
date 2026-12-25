module

public import LSV.ArrowNode

@[expose] public section

noncomputable section
open MeasureTheory
namespace LSV.Arrows

variable {E C A : Type} {τ : E → ℝ}

/-! # Exact telescoping of jump increments on a simple finite cloud. -/
variable [AddCommGroup C] [AddCommGroup A]
variable {ω : Sample E}

theorem sum_telescope (h : DistinctTimes τ ω) (k₀ : C) (g : E → C) (f : C → A)
    (S : Finset (Fin ω.1))
    (hS : ∀ i ∈ S, ∀ j : Fin ω.1, τ (ω.2 j.val) < τ (ω.2 i.val) → j ∈ S) :
    f (k₀ + ∑ i ∈ S, g (ω.2 i.val)) =
      f k₀ + ∑ i ∈ S,
        (f (k₀ + before τ ω (τ (ω.2 i.val)) g + g (ω.2 i.val)) -
         f (k₀ + before τ ω (τ (ω.2 i.val)) g)) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hs | hs
    · simp [hs]
    obtain ⟨i, hi, hmax⟩ := S.exists_max_image (fun j ↦ τ (ω.2 j.val)) hs
    have her : S.erase i = Finset.univ.filter (fun j ↦ τ (ω.2 j.val) < τ (ω.2 i.val)) := by
      ext j
      simp only [Finset.mem_erase,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun hj ↦ lt_of_le_of_ne (hmax j hj.2) (fun e ↦ hj.1 (h e)),
        fun hj ↦ ⟨fun e ↦ hj.ne (congrArg (fun a : Fin ω.1 ↦ τ (ω.2 a.val)) e), hS i hi j hj⟩⟩
    have hprior : ∑ j ∈ S.erase i, g (ω.2 j.val) = before τ ω (τ (ω.2 i.val)) g := by
      rw [her,Finset.sum_filter]
      rfl
    have hind := ih (S.erase i) (Finset.erase_ssubset hi) (by
      rw [her]
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact fun j hj l hl ↦ hl.trans hj)
    rw [← Finset.sum_erase_add _ _ hi,← add_assoc, hprior]
    rw [← Finset.sum_erase_add S (fun j ↦
      f (k₀ + before τ ω (τ (ω.2 j.val)) g + g (ω.2 j.val)) -
      f (k₀ + before τ ω (τ (ω.2 j.val)) g)) hi, ← add_assoc, ← hind, hprior]
    abel

theorem chain_rule (h : DistinctTimes τ ω) (k₀ : C) (g : E → C) (f : C → A) (t : ℝ) :
    f (k₀ + through τ ω t g) = f k₀ + through τ ω t fun e ↦
      f (k₀ + before τ ω (τ e) g + g e) - f (k₀ + before τ ω (τ e) g) := by
  have he := sum_telescope h k₀ g f (Finset.univ.filter (fun i ↦ τ (ω.2 i.val) ≤ t)) (by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun i hi j hj ↦ hj.le.trans hi)
  rw [Finset.sum_filter,Finset.sum_filter] at he
  exact he

variable (τ) (act : E → C → C) (k₀ : C)

def reward (f : C → A) (e : E) (ω : Sample E) : A :=
  f (act e (left τ act k₀ ω (τ e))) - f (left τ act k₀ ω (τ e))

theorem reward_causal (f : C → A) : Causal τ (reward τ act k₀ f) := by
  intro e ω η h
  unfold reward
  rw [left_agree τ act k₀ h]

theorem change_of_state (h : DistinctTimes τ ω) (f : C → A) (t : ℝ) :
    f (node τ act k₀ ω t) = f k₀ + through τ ω t (fun e ↦ reward τ act k₀ f e ω) := by
  rw [node,chain_rule h k₀ (fun e ↦ jump τ act k₀ e ω) f t]
  apply congrArg (f k₀ + ·)
  apply congrArg (through τ ω t)
  funext e
  rw [← left_eq]
  simp [jump,reward]

theorem left_eq_node_of_noHit {t : ℝ} (h : ∀ i : Fin ω.1, τ (ω.2 i.val) ≠ t) :
    left τ act k₀ ω t = node τ act k₀ ω t := by
  rw [left_eq,node]
  unfold before through total
  apply congrArg (k₀ + ·)
  apply Finset.sum_congr rfl
  intro i _
  simp only [le_iff_lt_or_eq, h i, or_false]

end LSV.Arrows
