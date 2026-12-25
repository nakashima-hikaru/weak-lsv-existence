module

public import LSV.NormalCompensation

@[expose] public section

/-!
# Lemma 6.1. A deterministic stopped-grid Taylor bound

The Taylor bets stop immediately after the first sampled increment
larger than twice the jump bound. A bad partition pays for this single
increment using its sampled maximum and for the remaining bounded test.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.NormalStep

variable {Ω : Type*} {K : I → Ω → ℝ} {e : ℝ} {n k : ℕ}

def inc (K : I → Ω → ℝ) (n k : ℕ) (ω : Ω) :=
  K (node n (k+1)) ω - K (node n k) ω

def good (K : I → Ω → ℝ) (e : ℝ) (n k : ℕ) : Set Ω :=
  {ω | ∀ i < k, |inc K n i ω| ≤ 2 * e}

def predict (θ : ℝ) (K : I → Ω → ℝ) (e : ℝ) (n k : ℕ) : Ω → ℂ :=
  (good K e n k).indicator (bet θ K (node n k) (node n (k+1)))

def account (θ : ℝ) (K : I → Ω → ℝ) (e : ℝ) (n k : ℕ) (ω : Ω) :=
  heat θ 0 (K 0 ω) + ∑ i ∈ Finset.range k, predict θ K e n i ω

def fee (θ : ℝ) (K : I → Ω → ℝ) (e : ℝ) (n k : ℕ) (ω : Ω) :=
  8 * |θ|^3 * e * (inc K n k ω)^2 + 3 * θ^4 * (h n)^2

def total (θ : ℝ) (K : I → Ω → ℝ) (e : ℝ) (n k : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range k, fee θ K e n i ω

lemma next_good (K : I → Ω → ℝ) (e : ℝ) (n k : ℕ) (ω : Ω) :
    ω ∈ good K e n (k+1) ↔ ω ∈ good K e n k ∧ |inc K n k ω| ≤ 2 * e := by
  change (∀ i < k+1, _) ↔ (∀ i < k, _) ∧ _
  exact Nat.forall_lt_succ_right

lemma account_good {ω : Ω} (hω : ω ∈ good K e n k) (θ : ℝ) :
    account θ K e n (k+1) ω = account θ K e n k ω +
      bet θ K (node n k) (node n (k+1)) ω := by
  simp only [account, Finset.sum_range_succ, predict, indicator_of_mem hω, add_assoc]

lemma account_bad {ω : Ω} (hω : ω ∉ good K e n k) (θ : ℝ) :
    account θ K e n (k+1) ω = account θ K e n k ω := by
  simp only [account, Finset.sum_range_succ, predict, indicator_of_notMem hω, add_zero]

lemma inc_sq (K : I → Ω → ℝ) (ω : Ω) (hk : k < size n) :
    (inc K n k ω)^2 ≤ 4 * (mx K n ω)^2 := by
  have hd := (norm_sub_le (K (node n (k+1)) ω) (K (node n k) ω)).trans
    (add_le_add (le_mx K n hk ω) (le_mx K n hk.le ω))
  have hh := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [Real.norm_eq_abs, sq_abs] at hh
  exact hh.trans (le_of_eq (by ring))

lemma increment_bound (K : I → Ω → ℝ) (ω : Ω) {n k : ℕ} (hk : k < size n) (θ : ℝ) :
    ‖heat θ (node n (k+1)) (K (node n (k+1)) ω) -
      heat θ (node n k) (K (node n k) ω) - bet θ K (node n k) (node n (k+1)) ω‖ ≤
      ‖jumpErr θ (inc K n k ω)‖ + 3 * θ^4 * (h n)^2 := by
  unfold bet
  rw [node_step hk]
  exact step_norm _ _ _ _ _ _ (node_step hk) (node n (k+1)).property.2 (h_pos n).le

lemma account_bound (K : I → Ω → ℝ) (ω : Ω) {n k : ℕ} (hk : k < size n) (θ : ℝ)
    (hg : ω ∈ good K e n k)
    (hb : ‖heat θ (node n k) (K (node n k) ω) - account θ K e n k ω‖ ≤
      total θ K e n k ω) :
    ‖heat θ (node n (k+1)) (K (node n (k+1)) ω) - account θ K e n (k+1) ω‖ ≤
      total θ K e n k ω + (‖jumpErr θ (inc K n k ω)‖ + 3 * θ^4 * (h n)^2) := by
  rw [account_good hg]
  have hl := (norm_add_le _ _).trans (add_le_add hb (increment_bound K ω hk θ))
  convert hl using 2
  abel

lemma stopped_bound (K : I → Ω → ℝ) (ω : Ω) (θ : ℝ) (he : 0 < e)
    {n k : ℕ} (hk : k ≤ size n) :
    (ω ∈ good K e n k →
      ‖heat θ (node n k) (K (node n k) ω) - account θ K e n k ω‖ ≤ total θ K e n k ω) ∧
    (ω ∉ good K e n k →
      ‖account θ K e n k ω‖ ≤ total θ K e n k ω + 1 + 16 * θ^2 * (mx K n ω)^2) := by
  induction k with
  | zero => simp [account, good, total]
  | succ k ih =>
    obtain ⟨h0,h1⟩ := ih (Nat.le_of_succ_le hk)
    have ht : total θ K e n (k+1) ω = total θ K e n k ω + fee θ K e n k ω :=
      Finset.sum_range_succ _ _
    constructor
    · intro hg
      obtain ⟨hg,h'⟩ := (next_good _ _ _ _ _).mp hg
      rw [ht]
      exact (account_bound K ω hk θ hg (h0 hg)).trans (add_le_add le_rfl
        (add_le_add (jump_cube θ _ h') le_rfl))
    · intro _
      rw [ht]
      have hc : 0 ≤ 8 * |θ|^3 * e * (inc K n k ω)^2 := by positivity
      by_cases hg : ω ∈ good K e n k
      · have hB := account_bound K ω hk θ hg (h0 hg)
        have hS := (jump_sq θ _).trans
          (mul_le_mul_of_nonneg_left (inc_sq K ω hk) (show 0 ≤ 4 * θ^2 by positivity))
        have hT := heat_norm θ (K (node n (k+1)) ω) (node n (k+1)).property.2
        have hR := norm_sub_le (heat θ (node n (k+1)) (K (node n (k+1)) ω))
          (heat θ (node n (k+1)) (K (node n (k+1)) ω) - account θ K e n (k+1) ω)
        rw [sub_sub_cancel] at hR
        unfold fee
        linarith
      · rw [account_bad hg]
        have hf : 0 ≤ fee θ K e n k ω := by unfold fee; positivity
        exact (h1 hg).trans (by linarith)

theorem terminal_bound (K : I → Ω → ℝ) (ω : Ω) (θ : ℝ) (he : 0 < e) (n : ℕ)
    {H : ℝ} (hh : (mx K n ω)^2 ≤ H) :
    ‖heat θ 1 (K 1 ω) - account θ K e n (size n) ω‖ ≤
      total θ K e n (size n) ω +
        (good K e n (size n))ᶜ.indicator (fun _ ↦ 2 + 16 * θ^2 * H) ω := by
  obtain ⟨ha,hb⟩ := stopped_bound K ω θ he (le_refl (size n))
  by_cases hg : ω ∈ good K e n (size n)
  · rw [indicator_of_notMem (notMem_compl_iff.mpr hg), add_zero]
    simpa using ha hg
  rw [indicator_of_mem (show ω ∈ (good K e n (size n))ᶜ from hg)]
  refine (norm_sub_le _ _).trans ?_
  have ht := heat_norm θ (K 1 ω) (le_refl 1)
  have hS := mul_le_mul_of_nonneg_left hh (show 0 ≤ 16 * θ^2 by positivity)
  linarith [hb hg]

end LSV.NormalStep
