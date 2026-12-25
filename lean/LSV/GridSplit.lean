module

public import LSV.GridReferenceEnergy
public import LSV.Split
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# §5. Instantiating the finite-dimensional field by the Bernstein rates
-/

noncomputable section
open MeasureTheory Filter Set
namespace LSV.BernsteinGrid
open Split

abbrev Node (N : ℕ) := Fin (N+1)

def Q (q : ℝ → ProbabilityMeasure ℝ) (N : ℕ) (t : ℝ) (k : Node N) :=
  mass (q t : Measure ℝ) N k

def D (L : ℝ → Measure ℝ) (N : ℕ) (t : ℝ) (k l : Node N) :=
  (N:ℝ) * F (L t) N l * lap (single k) l - H (L t) N l * back (single k) l

structure Input (q : ℝ → ProbabilityMeasure ℝ) (L : ℝ → Measure ℝ) (T : ℝ) (N : ℕ) : Prop where
  deg : 2 ≤ N
  fp : WeakFP T q L
  price : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1
  speed : ∀ᵐ t ∂volume.restrict (Ioc 0 T), IsFiniteMeasure (L t) ∧
    ∀ᵐ u ∂L t, u ∈ Icc (0:ℝ) 1
  total : IntegrableOn (totalRate L) (Ioc 0 T)
  meas : ∀ k ≤ N, AEStronglyMeasurable (fun t ↦ H (L t) N k)
    (volume.restrict (Ioc 0 T))

variable {q : ℝ → ProbabilityMeasure ℝ} {L : ℝ → Measure ℝ} {T s b : ℝ} {N : ℕ}

lemma site_bound (hN : 0 < N) (k : Node N) : site N k ∈ Icc (0:ℝ) 1 := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le, (div_le_one hn).mpr
    (by exact_mod_cast (Nat.le_of_lt_succ k.isLt))⟩

lemma D_sum (L : ℝ → Measure ℝ) (N : ℕ) (t : ℝ) (k : Node N) :
    (∑ l, D L N t k l) = J (L t) N (k.val+1) - J (L t) N k := by
  have h := edge_divergence (Nat.le_of_lt_succ k.isLt) (F (L t) N) (H (L t) N)
    (F0 _ _) (H0 _ _) (Fout _ _) (Hout _ _)
  rw [← Fin.sum_univ_eq_sum_range] at h
  exact h

lemma D_offdiag {t : ℝ} {k l : Node N} (hne : k ≠ l) (hN : 0 < N)
    (hl : 0 ≤ H (L t) N l) : 0 ≤ D L N t k l := by
  have he : single k l = 0 := ite_eq_right (fun h ↦ hne (Fin.ext h.symm))
  have hu : 0 ≤ single k (l.val+1) := by unfold single; split <;> norm_num
  have hd : 0 ≤ single k (l.val-1) := by unfold single; split <;> norm_num
  have hf : 0 ≤ F (L t) N l :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (site_bound hN l).2)) hl
  rw [D, lap, back, he, mul_zero, sub_zero, zero_sub, mul_neg, sub_neg_eq_add]
  exact add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hf) (add_nonneg hu hd))
    (mul_nonneg hl hd)

namespace Input
variable (P : Input q L T N)
include P

lemma positive_degree : 0 < N := lt_of_lt_of_le (by decide) P.deg

lemma H_int (k : Node N) : IntegrableOn (fun t ↦ H (L t) N k) (Ioc 0 T) := by
  have hn : (0:ℝ) < N := by exact_mod_cast P.positive_degree
  apply (P.total.const_mul (N:ℝ)).mono' (P.meas k (Nat.le_of_lt_succ k.isLt))
  filter_upwards [P.speed] with t ht
  let := ht.1
  have he := H_sum ht.2 P.positive_degree
  rw [Real.norm_eq_abs,abs_of_nonneg (H_nonneg ht.2 N k),totalRate, ← he]
  rw [← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  exact Finset.single_le_sum (f := H (L t) N) (fun _ _ ↦ H_nonneg ht.2 _ _)
    (Finset.mem_range.mpr k.isLt)

lemma H_restrict (hs : 0 ≤ s) (hb : b ≤ T) (k : Node N) :
    IntegrableOn (fun t ↦ H (L t) N k) (Icc s b) := by
  unfold IntegrableOn
  rw [← restrict_Ioc_eq_restrict_Icc]
  exact (P.H_int k).mono_set (Ioc_subset_Ioc hs hb)

lemma on_block (hs : 0 ≤ s) (hb : b ≤ T) :
    ∀ᵐ t ∂volume.restrict (Icc s b), ∀ k : Node N, 0 ≤ H (L t) N k := by
  rw [← restrict_Ioc_eq_restrict_Icc]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs hb) P.speed]
    with t ht
  let := ht.1
  exact fun _ ↦ H_nonneg ht.2 N _

lemma reference (hs : 0 ≤ s) (hsb : s ≤ b) (hb : b ≤ T) :
    Split.Reference (D L N) (Q q N) s b := by
  refine ⟨hsb,?_,?_,?_,?_⟩
  · intro k l
    have h := P.H_restrict hs hb l
    exact (((h.const_mul _).const_mul _).mul_const _).sub (h.mul_const _)
  · filter_upwards [P.on_block hs hb] with t ht
    exact fun k l h ↦ D_offdiag h P.positive_degree (ht l)
  · intro k
    apply (gridref P.fp P.speed P.deg (Nat.le_of_lt_succ k.isLt)).1.mono
    rw [uIcc_of_le hsb, uIcc_of_le ((hs.trans hsb).trans hb)]
    exact Icc_subset_Icc hs hb
  · rw [ae_all_iff]
    intro k
    rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs hb)
      (gridref P.fp P.speed P.deg (Nat.le_of_lt_succ k.isLt)).2] with t ht
    rw [D_sum]
    exact ht

theorem Q_lower (hs : 0 ≤ s) (hsb : s ≤ b) (hb : b ≤ T) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc s b, ∀ k : Node N, c ≤ Q q N t k := by
  obtain ⟨c,hc,h⟩ := gridpositive P.fp ((hs.trans hsb).trans hb) P.price N
  exact ⟨c,hc,fun _ ht k ↦ h k (Nat.le_of_lt_succ k.isLt) _ (Icc_subset_Icc hs hb ht)⟩

theorem Q_sum {t : ℝ} (ht : t ∈ Icc 0 T) : ∑ k, Q q N t k = 1 := by
  have h := mass_sum ((P.price _ ht).mono (fun _ hu ↦ Ioo_subset_Icc_self hu)) N
  rw [← Fin.sum_univ_eq_sum_range, probReal_univ] at h
  exact h

theorem grid_exists (hs : 0 ≤ s) (hsb : s ≤ b) (hb : b ≤ T) {ι : Type*} [Fintype ι]
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (i₀ : ι) {m : Node N → ι → ℝ}
    (hm : 0 ≤ m) (hm' : ∀ k, ∑ i, m k i = Q q N s k) :
    ∃ n : ℝ → Node N → ι → ℝ, Solves v (D L N) (Q q N) s b m n ∧
      ∀ n', Solves v (D L N) (Q q N) s b m n' → EqOn n' n (Icc s b) := by
  obtain ⟨_,hc,h⟩ := P.Q_lower hs hsb hb
  exact exists_unique_split hv i₀ (P.reference hs hsb hb) hc h hm hm'

end Input
end LSV.BernsteinGrid
