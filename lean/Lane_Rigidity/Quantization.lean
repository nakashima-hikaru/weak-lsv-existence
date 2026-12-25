/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
The auxiliary rigidity argument: explicit common finite partitions by both compactified level h
and mixing fraction a. No continuity of the RN derivative is assumed.
-/
module

public import Lane_Rigidity.Pair
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace LSV.Rigidity

def clampBin (n k : ℕ) : Fin (n+2) :=
  ⟨min k (n+1), Nat.lt_succ_of_le (min_le_right _ _)⟩

def quant (n : ℕ) (x : ℝ) : Fin (n+2) := clampBin n ⌊((n : ℝ)+1)*x⌋₊

theorem quant_measurable (n : ℕ) : Measurable (quant n) :=
  (measurable_of_countable (clampBin n)).comp
    ((measurable_const.mul measurable_id).nat_floor)

theorem quant_val (n : ℕ) {x : ℝ} (h : x ≤ 1) :
    (quant n x).val = ⌊((n : ℝ)+1)*x⌋₊ := by
  have hm : ((n : ℝ)+1)*x ≤ ((n+1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact mul_le_of_le_one_right (by positivity) h
  have hh := Nat.floor_mono hm
  rw [Nat.floor_natCast] at hh
  exact min_eq_left hh

theorem quant_dist (n : ℕ) {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (h : quant n x = quant n y) :
    dist x y < 1 / ((n : ℝ)+1) := by
  have he := congrArg Fin.val h
  rw [quant_val n hx.2, quant_val n hy.2] at he
  have hn : 0 < (n : ℝ)+1 := by positivity
  have h₁ := Nat.floor_le (mul_nonneg hn.le hx.1)
  have h₂ := Nat.floor_le (mul_nonneg hn.le hy.1)
  have h₃ := Nat.lt_floor_add_one (((n : ℝ)+1)*x)
  have h₄ := Nat.lt_floor_add_one (((n : ℝ)+1)*y)
  rw [he] at h₁ h₃
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [neg_lt, lt_div_iff₀ hn]
    linarith
  · rw [lt_div_iff₀ hn]
    linarith

theorem quant_limit {z : ℕ → ℝ} {x : ℝ} (hz : ∀ n, 0 ≤ z n ∧ z n ≤ 1)
    (hx : 0 ≤ x ∧ x ≤ 1) (he : ∀ n, quant n (z n) = quant n x) :
    Tendsto z atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg)
    (fun n => (quant_dist n (hz n) hx (he n)).le)

def bins (n : ℕ) := Fintype.card (Fin (n+2) × Fin (n+2))

variable {α : Type*}

def classify (v a : α → ℝ) (n : ℕ) (x : α) : Fin (bins n) :=
  Fintype.equivFin (Fin (n+2) × Fin (n+2)) (quant n (level (v x)), quant n (a x))

theorem classify_measurable [MeasurableSpace α] {v a : α → ℝ}
    (hv : Measurable v) (ha : Measurable a) (n : ℕ) :
    Measurable (classify v a n) := by
  have hm : Measurable (fun x => level (v x)) := hv.div (measurable_const.add hv)
  exact (measurable_of_finite (Fintype.equivFin (Fin (n+2) × Fin (n+2)))).comp
    (((quant_measurable n).comp hm).prodMk ((quant_measurable n).comp ha))

theorem classify_limit {v a : α → ℝ} (hv : ∀ x, 0 < v x)
    (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) {x : α} {y : ℕ → α}
    (h : ∀ n, classify v a n (y n) = classify v a n x) :
    Tendsto (fun n => v (y n)) atTop (𝓝 (v x)) ∧
    Tendsto (fun n => a (y n)) atTop (𝓝 (a x)) := by
  have he (n : ℕ) :
      (quant n (level (v (y n))), quant n (a (y n))) =
        (quant n (level (v x)), quant n (a x)) :=
    (Fintype.equivFin (Fin (n+2) × Fin (n+2))).injective (h n)
  have hb (z : α) : 0 ≤ level (v z) ∧ level (v z) ≤ 1 :=
    ⟨(level_mem (hv z)).1.le,(level_mem (hv z)).2.le⟩
  have hl : Tendsto (fun n => level (v (y n))) atTop (𝓝 (level (v x))) :=
    quant_limit (fun n => hb (y n)) (hb x) (fun n => congrArg Prod.fst (he n))
  have hc := hl.div (tendsto_const_nhds.sub hl)
    (sub_pos.mpr (level_mem (hv x)).2).ne'
  change Tendsto (fun n => level (v (y n)) / (1 - level (v (y n)))) atTop
    (𝓝 (level (v x) / (1 - level (v x)))) at hc
  simp_rw [level_inverse (hv _)] at hc
  exact ⟨hc, quant_limit (fun n => ha (y n)) (ha x) (fun n => congrArg Prod.snd (he n))⟩

def kernel (v a : α → ℝ) (p : α × α) : ℝ := K (v p.1) (v p.2) (a p.1) (a p.2)

theorem kernel_limit {v a : α → ℝ} (hv : ∀ x, 0 < v x)
    (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) {p : α × α} {q : ℕ → α × α}
    (h₁ : ∀ n, classify v a n (q n).1 = classify v a n p.1)
    (h₂ : ∀ n, classify v a n (q n).2 = classify v a n p.2) :
    Tendsto (fun n => kernel v a (q n)) atTop (𝓝 (kernel v a p)) := by
  obtain ⟨h₃,h₄⟩ := classify_limit hv ha (x := p.1) (y := fun n => (q n).1) h₁
  obtain ⟨h₅,h₆⟩ := classify_limit hv ha (x := p.2) (y := fun n => (q n).2) h₂
  exact ((h₃.mul h₄).add (h₅.mul h₆)).div (h₃.add h₅) (add_pos (hv p.1) (hv p.2)).ne'

/-- The oscillation is small on *all* points of the cell rectangle
containing p, including points outside the support of the reference law. -/
theorem kernel_oscillation {v a : α → ℝ} (hv : ∀ x, 0 < v x)
    (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (p : α × α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ q : α × α, classify v a n q.1 = classify v a n p.1 →
      classify v a n q.2 = classify v a n p.2 →
      dist (kernel v a q) (kernel v a p) < ε := by
  classical
  let bad (n : ℕ) := ∃ q : α × α, classify v a n q.1 = classify v a n p.1 ∧
    classify v a n q.2 = classify v a n p.2 ∧ ε ≤ dist (kernel v a q) (kernel v a p)
  let w := fun n => if h : bad n then h.choose else p
  have hw₁ (n : ℕ) : classify v a n (w n).1 = classify v a n p.1 := by
    by_cases h : bad n
    · simpa only [w,dite_eq_left h] using h.choose_spec.1
    · simp only [w,dite_eq_right h]
  have hw₂ (n : ℕ) : classify v a n (w n).2 = classify v a n p.2 := by
    by_cases h : bad n
    · simpa only [w,dite_eq_left h] using h.choose_spec.2.1
    · simp only [w,dite_eq_right h]
  have hlim := kernel_limit hv ha (p := p) (q := w) hw₁ hw₂
  filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with n hn
  intro q h₁ h₂
  by_contra! hh
  have hbad : bad n := ⟨q,h₁,h₂,hh⟩
  simp only [w,dite_eq_left hbad] at hn
  exact not_lt_of_ge hbad.choose_spec.2.2 hn

end LSV.Rigidity
