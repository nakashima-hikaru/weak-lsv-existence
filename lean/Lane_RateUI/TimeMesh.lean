module

public import Lane_RateUI.Dyadic

@[expose] public section

/-! §6–7: deterministic predecessor on the actual half-open dyadic intervals.
It gives the predictable approximation from below, including the endpoint at 1. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.Lag
namespace Dyadic

def boundary (n k : ℕ) : I := projIcc 0 1 zero_le_one ((k:ℝ)*mesh₁ n)

lemma boundary_val {n k : ℕ} (hk : k ≤ 2^(n+1)) :
    (boundary n k : ℝ) = (k:ℝ) * mesh₁ n := by
  have h1 : (k:ℝ) ≤ (2:ℝ)^(n+1) := by exact_mod_cast hk
  have hs : (k:ℝ) * mesh₁ n ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact mul_nonneg (Nat.cast_nonneg k) (mesh_pos zero_lt_one _).le
    · rw [mesh₁,mesh,mul_one_div,div_le_iff₀ (by positivity : 0 < (2:ℝ)^(n+1)),one_mul]
      exact h1
  rw [boundary,projIcc_of_mem zero_le_one hs]

lemma cell_iff {n k : ℕ} (hk : k < 2^(n+1)) (t : I) :
    t ∈ Ioc (boundary n k) (boundary n (k+1)) ↔ (t:ℝ) ∈ cell₁ n k := by
  change (boundary n k : ℝ) < (t:ℝ) ∧ (t:ℝ) ≤ (boundary n (k+1):ℝ) ↔ _
  rw [boundary_val hk.le,boundary_val hk,Nat.cast_succ]
  rfl

lemma existing (n : ℕ) {t : I} (ht : 0 < t) :
    ∃ k < 2^(n+1), (t:ℝ) ∈ cell₁ n k := by
  have h : (t:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨ht,t.property.2⟩
  rw [← domain 1 (n+1)] at h
  exact cover (mesh_pos zero_lt_one (n+1)).le _ h

lemma unique {n k l : ℕ} {u : ℝ} (hk : u ∈ cell₁ n k) (hl : u ∈ cell₁ n l) : k = l := by
  have hp := (mesh_pos (T:=1) zero_lt_one (n+1)).le
  rcases lt_trichotomy k l with h|h|h
  · exact False.elim (Set.disjoint_left.mp (separate hp h) hk hl)
  · exact h
  · exact False.elim (Set.disjoint_left.mp (separate hp h) hl hk)

def previous (n : ℕ) (t : I) : I :=
  if h : 0 < t then boundary n (existing n h).choose else 0

lemma previous_zero (n : ℕ) : previous n 0 = 0 := by simp [previous]

lemma previous_in {n : ℕ} {t : I} (ht : 0 < t) :
    previous n t < t ∧ (t:ℝ) ≤ (previous n t : ℝ) + mesh₁ n := by
  rw [previous,dite_eq_left ht]
  obtain ⟨hk,h⟩ := (existing n ht).choose_spec
  refine ⟨((cell_iff hk t).2 h).1,?_⟩
  rw [boundary_val hk.le]
  simpa only [add_mul,one_mul] using h.2

lemma previous_eq {n k : ℕ} {t : I} (h : (t:ℝ) ∈ cell₁ n k) :
    previous n t = boundary n k := by
  have ht : (0:I) < t := by
    change (0:ℝ) < (t:ℝ)
    exact lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) (mesh_pos zero_lt_one _).le) h.1
  rw [previous,dite_eq_left ht,unique (existing n ht).choose_spec.2 h]

lemma previous_le (n : ℕ) (t : I) : previous n t ≤ t := by
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with h|h
  · rw [← h,previous_zero]
  · exact (previous_in h).1.le

lemma previous_limit (t : I) : Tendsto (fun n => previous n t) atTop (𝓝 t) := by
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with h|h
  · rw [← h]
    simp only [previous_zero]
    exact tendsto_const_nhds
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hl : Tendsto mesh₁ atTop (𝓝 0) := (mesh_limit 1).comp (tendsto_add_atTop_nat 1)
  filter_upwards [hl.eventually (gt_mem_nhds hε)] with n hn
  change dist ((previous n t):ℝ) (t:ℝ) < ε
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.2 (show
    (previous n t:ℝ) ≤ (t:ℝ) from previous_le n t))]
  have hx := (previous_in (n:=n) h).2
  exact lt_of_le_of_lt (sub_le_iff_le_add'.2 hx) hn

lemma previous_strict_limit {t : I} (ht : 0 < t) :
    Tendsto (fun n => previous n t) atTop (𝓝[<] t) :=
  tendsto_nhdsWithin_iff.2 ⟨previous_limit t,Eventually.of_forall fun _ => (previous_in ht).1⟩

/-- The inclusive past endpoint of the paper, as distinguished from the strict
predecessor used above only for predictable modification. -/
def index (n : ℕ) (t : I) : ℕ := ⌊(t:ℝ) / mesh₁ n⌋₊
def delayed (n : ℕ) (t : I) : I := boundary n (index n t)

lemma index_le (n : ℕ) (t : I) : index n t ≤ 2^(n+1) := by
  have h : ((index n t):ℝ) ≤ ((2^(n+1):ℕ):ℝ) := by
    refine (Nat.floor_le (div_nonneg t.property.1 (mesh_pos zero_lt_one (n+1)).le)).trans ?_
    rw [mesh,one_div,div_inv_eq_mul]
    push_cast
    exact mul_le_of_le_one_left (by positivity) t.property.2
  exact_mod_cast h

lemma delayed_le (n : ℕ) (t : I) : delayed n t ≤ t := by
  change (boundary n (index n t):ℝ) ≤ (t:ℝ)
  rw [boundary_val (index_le n t)]
  exact (le_div_iff₀ (mesh_pos zero_lt_one (n+1))).mp
    (Nat.floor_le (div_nonneg t.property.1 (mesh_pos zero_lt_one (n+1)).le))

lemma delayed_max {n k : ℕ} (hk : k ≤ 2^(n+1)) {t : I} (hs : boundary n k ≤ t) :
    boundary n k ≤ delayed n t := by
  change (boundary n k:ℝ) ≤ (t:ℝ) at hs
  rw [boundary_val hk] at hs
  have hi : k ≤ index n t := Nat.le_floor ((le_div_iff₀ (mesh_pos zero_lt_one (n+1))).2 hs)
  change (boundary n k:ℝ) ≤ (boundary n (index n t):ℝ)
  rw [boundary_val hk,boundary_val (index_le n t)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (mesh_pos zero_lt_one _).le

lemma delayed_limit (t : I) : Tendsto (fun n => delayed n t) atTop (𝓝 t) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (previous_limit t) tendsto_const_nhds _ (fun n => delayed_le n t)
  intro n
  change previous n t ≤ delayed n t
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with h|h
  · rw [← h,previous_zero]
    exact bot_le
  have hl := previous_le n t
  rw [previous,dite_eq_left h] at hl ⊢
  exact delayed_max (existing n h).choose_spec.1.le hl

end Dyadic
end LSV.RateControl
