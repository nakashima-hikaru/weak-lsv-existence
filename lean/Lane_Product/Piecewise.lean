module

public import Lane_Product.GridDynamics

@[expose] public section

/-!
# Gluing prelimit evolutions over fine grid endpoints.

The same path CDF on both adjacent closed blocks is used at the common
endpoint. No common representative there is required for the rates.
-/

noncomputable section
open MeasureTheory Filter Set
namespace LSV.ProductMeasure
open Forward

variable {s t u d : ℝ} {Q F H r p S G : Point → ℝ}

theorem ac_join {f : ℝ → ℝ} (hs : s ≤ t) (hu : t ≤ u)
    (h : AbsolutelyContinuousOnInterval f s t) (g : AbsolutelyContinuousOnInterval f t u) :
    AbsolutelyContinuousOnInterval f s u := by
  have hi := h.intervalIntegrable_deriv.trans g.intervalIntegrable_deriv
  have ht := hi.absolutelyContinuousOnInterval_intervalIntegral
    (show t ∈ uIcc s u from Icc_subset_uIcc ⟨hs,hu⟩)
  have hc : AbsolutelyContinuousOnInterval (fun _ => f t) s u :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  apply (hc.add ht).congr
  intro x hx
  rw [uIcc_of_le (hs.trans hu)] at hx
  have htx : AbsolutelyContinuousOnInterval f t x := by
    rcases le_total x t with h₁|h₁
    · apply h.mono
      rw [uIcc_of_ge h₁,uIcc_of_le hs]
      exact Icc_subset_Icc hx.1 le_rfl
    · apply g.mono
      rw [uIcc_of_le h₁,uIcc_of_le hu]
      exact Icc_subset_Icc le_rfl hx.2
  change f t + (∫ v in t..x, deriv f v) = f x
  rw [htx.integral_deriv_eq_sub]
  ring

theorem Dynamics.join (h : Dynamics Q F H r p S G d s t)
    (g : Dynamics Q F H r p S G d t u) (hst : s ≤ t) (htu : t ≤ u) :
    Dynamics Q F H r p S G d s u := by
  refine ⟨fun y => ac_join hst htu (h.ac y) (g.ac y), h.shift,?_,?_⟩
  · rw [← Ioc_union_Ioc_eq_Ioc hst htu,ae_restrict_union_iff]
    exact ⟨h.step,g.step⟩
  · rw [← Ioc_union_Ioc_eq_Ioc hst htu,ae_restrict_union_iff]
    exact ⟨h.deriv,g.deriv⟩

theorem Dynamics.empty (hG : ∀ x : Point, G x = S (x.1,x.2+d)) :
    Dynamics Q F H r p S G d t t := by
  refine ⟨?_,hG,?_,?_⟩
  · intro y
    have h : AbsolutelyContinuousOnInterval (fun _ => S (t,y)) t t :=
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    apply h.congr
    intro x hx
    simp at hx
    rw [hx]
  · simp
  · simp

theorem Dynamics.blocks (hG : ∀ x : Point, G x = S (x.1,x.2+d))
    (a : ℕ → ℝ) (n : ℕ) (ha : Monotone a)
    (h : ∀ i < n, a i < a (i+1) → Dynamics Q F H r p S G d (a i) (a (i+1))) :
    Dynamics Q F H r p S G d (a 0) (a n) := by
  induction n with
  | zero => exact Dynamics.empty hG
  | succ n ih =>
    have h₀ := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    rcases (ha (Nat.le_succ n)).eq_or_lt with he|hl
    · rw [← he]
      exact h₀
    exact h₀.join (h n (Nat.lt_succ_self _) hl) (ha (Nat.zero_le _)) hl.le

/-- Any interior endpoints can cut through the first and last
blocks. Blocks not meeting the interval are shortened to a singleton. -/
theorem Dynamics.cover (hG : ∀ x : Point, G x = S (x.1,x.2+d))
    (a : ℕ → ℝ) (n : ℕ) (ha : Monotone a)
    (hs : a 0 ≤ s) (ht : s ≤ t) (hn : t ≤ a n)
    (h : ∀ i < n, ∀ x y, s ≤ x → y ≤ t → x < y → a i ≤ x → y ≤ a (i+1) →
      Dynamics Q F H r p S G d x y) :
    Dynamics Q F H r p S G d s t := by
  let b := fun i => min t (max s (a i))
  have hb : Monotone b := fun _ _ hij => min_le_min le_rfl (max_le_max le_rfl (ha hij))
  have he : b 0 = s := by simp [b,max_eq_left hs,min_eq_right ht]
  have hf : b n = t := min_eq_left (hn.trans (le_max_right _ _))
  rw [← he,← hf]
  apply Dynamics.blocks hG b n hb
  intro i hi hlt
  have hmax : max s (a i) < t := lt_of_not_ge fun h' => by
    rw [show b i = t from min_eq_left h'] at hlt
    exact not_lt_of_ge (min_le_left _ _) hlt
  have hmin : s < a (i+1) := lt_of_not_ge fun h' => by
    rw [show b (i+1) = s from by simp [b,max_eq_left h',min_eq_right ht]] at hlt
    exact not_lt_of_ge (le_min ht (le_max_left _ _)) hlt
  exact h i hi _ _ (le_min ht (le_max_left _ _)) (min_le_left _ _) hlt
    (le_min ((le_max_right _ _).trans hmax.le) (le_max_right _ _))
    ((min_le_right _ _).trans_eq (max_eq_right hmin.le))

end LSV.ProductMeasure
