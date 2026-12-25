/-
§6 and §6: deterministic previous-interval averaging on an
equal-length partition. Inclusions at mesh points match dt = 1_(0,T] dx.
-/
module

public import LSV.ItoSums
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open MeasureTheory Filter Set LSV.Statement
open scoped ENNReal

namespace LSV.Lag
variable {δ T : ℝ} {n k : ℕ} {f : ℝ → ℝ}

def B (δ : ℝ) (k : ℕ) := Ioc ((k:ℝ)*δ) (((k:ℝ)+1)*δ)
def span (δ : ℝ) (n : ℕ) := Ioc 0 ((n:ℝ)*δ)
def mesh (T : ℝ) (n : ℕ) := T / 2^n

theorem mesh_pos (h : 0 < T) (n : ℕ) : 0 < mesh T n := by unfold mesh; positivity

theorem domain (T : ℝ) (n : ℕ) : span (mesh T n) (2^n) = Ioc 0 T := by
  unfold span mesh
  push_cast
  rw [mul_div_cancel₀ _ (by positivity)]

theorem measurable_B (δ : ℝ) (k : ℕ) : MeasurableSet (B δ k) := measurableSet_Ioc

theorem length (h : 0 ≤ δ) (k : ℕ) : volume.real (B δ k) = δ := by
  unfold B
  rw [Real.volume_real_Ioc, add_mul,one_mul,add_sub_cancel_left,max_eq_left h]

theorem union (h : 0 ≤ δ) (n : ℕ) : span δ (n+1) = span δ n ∪ B δ n := by
  unfold span B
  rw [Nat.cast_succ, Ioc_union_Ioc_eq_Ioc (by positivity)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h)]

theorem subset (h : 0 ≤ δ) (hk : k < n) : B δ k ⊆ span δ n :=
  Ioc_subset_Ioc (by positivity) (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Nat.succ_le_of_lt hk)) h)

theorem separate (h : 0 ≤ δ) {l : ℕ} (hl : k < l) : Disjoint (B δ k) (B δ l) :=
  Ioc_disjoint_Ioc_of_le (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Nat.succ_le_of_lt hl)) h)

theorem cover (h : 0 ≤ δ) (n : ℕ) {x : ℝ} (hx : x ∈ span δ n) :
    ∃ k < n, x ∈ B δ k := by
  induction n with
  | zero => simp [span] at hx
  | succ n ih =>
    rw [union h] at hx
    rcases hx with hx|hx
    · obtain ⟨k,hk,hx⟩ := ih hx
      exact ⟨k,Nat.lt_succ_of_lt hk,hx⟩
    · exact ⟨n,Nat.lt_succ_self _,hx⟩

theorem partition (h : 0 ≤ δ) (hf : ∀ k < n, IntegrableOn f (B δ k)) :
    IntegrableOn f (span δ n) ∧
      (∫ x in span δ n, f x) = ∑ k ∈ Finset.range n, ∫ x in B δ k, f x := by
  induction n with
  | zero => simp [span]
  | succ n ih =>
    obtain ⟨hi,he⟩ := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hh := hf n (Nat.lt_succ_self n)
    have hd : Disjoint (span δ n) (B δ n) := Ioc_disjoint_Ioc_of_le le_rfl
    rw [union h,setIntegral_union hd (measurable_B _ _) hi hh,he,Finset.sum_range_succ]
    exact ⟨hi.union hh,rfl⟩

def step (δ : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (B δ k).indicator (fun _ => meanBefore f δ k) x

theorem step_eq (h : 0 ≤ δ) (hk : k < n) {x : ℝ} (hx : x ∈ B δ k) :
    step δ n f x = meanBefore f δ k := by
  unfold step
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk),indicator_of_mem hx]
  intro l _ hl
  apply indicator_of_notMem
  intro hx'
  rcases lt_or_gt_of_ne hl with hl|hl
  · exact Set.disjoint_left.mp (separate h hl) hx' hx
  · exact Set.disjoint_left.mp (separate h hl) hx hx'

theorem step_int (h : 0 ≤ δ) (n : ℕ) (f J : ℝ → ℝ) :
    IntegrableOn (fun x => J (step δ n f x)) (span δ n) ∧
      (∫ x in span δ n, J (step δ n f x)) =
        ∑ k ∈ Finset.range n, δ * J (meanBefore f δ k) := by
  have he (k : ℕ) (hk : k < n) :
      EqOn (fun _ => J (meanBefore f δ k)) (fun x => J (step δ n f x)) (B δ k) :=
    fun _ hx => congrArg J (step_eq h hk hx).symm
  have hi (k : ℕ) (hk : k < n) : IntegrableOn (fun x => J (step δ n f x)) (B δ k) :=
    (integrableOn_const (C := J (meanBefore f δ k)) (s := B δ k)
      (by rw [B,Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).congr_fun
        (he k hk) (measurable_B δ k)
  obtain ⟨hi',hp⟩ := partition h hi
  refine ⟨hi',hp.trans ?_⟩
  apply Finset.sum_congr rfl
  intro k hk
  rw [← setIntegral_congr_fun (measurable_B _ _) (he k (Finset.mem_range.mp hk)),
    setIntegral_const,length h,smul_eq_mul]

theorem average_succ (f : ℝ → ℝ) (δ : ℝ) (k : ℕ) :
    meanBefore f δ (k+1) = (∫ x in B δ k, f x) / δ := by
  simp [meanBefore,B,Nat.cast_succ]

theorem step_sub {g : ℝ → ℝ} (h : 0 ≤ δ) (hf : IntegrableOn f (span δ n))
    (hg : IntegrableOn g (span δ n)) :
    step δ n (fun x => f x-g x) = fun x => step δ n f x-step δ n g x := by
  funext x
  unfold step
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hx : x ∈ B δ k
  · simp only [indicator_of_mem hx]
    cases k with
    | zero => simp [meanBefore]
    | succ k =>
      have hr := subset h (Nat.lt_of_succ_lt (Finset.mem_range.mp hk))
      rw [average_succ,average_succ,average_succ,
        integral_sub (hf.mono_set hr) (hg.mono_set hr),sub_div]
  · simp [indicator_of_notMem hx]

end LSV.Lag
