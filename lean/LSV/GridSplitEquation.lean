module

public import LSV.GridSplit

@[expose] public section

/-!
# §5. Equation (split) written as in the paper, including end edges
-/
noncomputable section
open MeasureTheory Filter Set
namespace LSV.BernsteinGrid
open Split
variable {ι : Type*} [Fintype ι] {N : ℕ}

def extend (x : Node N → ℝ) (k : ℕ) : ℝ := if h : k < N+1 then x ⟨k,h⟩ else 0

lemma extend_node (x : Node N → ℝ) (k : Node N) : extend x k = x k := by
  simp [extend,k.isLt]

def splitEdge (L : Measure ℝ) (p : Node N → ℝ) :=
  edge N (fun k ↦ F L N k * extend p k) (fun k ↦ H L N k * extend p k)

lemma splitEdge_zero (L : Measure ℝ) (p : Node N → ℝ) : splitEdge L p 0 = 0 := by
  simp [splitEdge,edge,prev,F0,H0]

lemma splitEdge_last (L : Measure ℝ) (p : Node N → ℝ) (hN : 0 < N) :
    splitEdge L p (N+1) = 0 := by
  simp [splitEdge,edge,prev,Fout,Hout,FN L hN]

lemma splitEdge_step (L : Measure ℝ) (p : Node N → ℝ) (k : ℕ) :
    splitEdge L p (k+1) = (N:ℝ) * (F L N (k+1) * extend p (k+1) - F L N k * extend p k)
      + H L N (k+1) * extend p (k+1) := by simp [splitEdge,edge,prev]

lemma splitEdge_balance (L : ℝ → Measure ℝ) (t : ℝ) (p : Node N → ℝ) (k : Node N) :
    ∑ l, D L N t k l * p l =
      splitEdge (L t) p (k.val+1) - splitEdge (L t) p k := by
  have h := edge_divergence (Nat.le_of_lt_succ k.isLt)
    (fun l ↦ F (L t) N l * extend p l) (fun l ↦ H (L t) N l * extend p l)
    (by rw [F0,zero_mul]) (by rw [H0,zero_mul]) (by rw [Fout,zero_mul]) (by rw [Hout,zero_mul])
  rw [← Fin.sum_univ_eq_sum_range] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro l _
  rw [extend_node,D]
  ring

variable {q : ℝ → ProbabilityMeasure ℝ} {L : ℝ → Measure ℝ} {T s b : ℝ}
  {v : ι → ℝ} {m : Node N → ι → ℝ} {n : ℝ → Node N → ι → ℝ}

def shares (v : ι → ℝ) (x : Node N → ι → ℝ) (i : ι) (k : Node N) :=
  fraction v (x k) i

theorem split_equation (h : Solves v (D L N) (Q q N) s b m n) :
    ∀ᵐ t ∂volume.restrict (Icc s b), ∀ k i, HasDerivAt (fun r ↦ n r k i)
      (splitEdge (L t) (shares v (n t) i) (k.val+1) -
       splitEdge (L t) (shares v (n t) i) k) t := by
  filter_upwards [h.deriv] with t ht
  intro k i
  rw [← splitEdge_balance]
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp ht k) i

theorem mass_bounds (P : Input q L T N) (hs : 0 ≤ s) (hb : b ≤ T)
    (h : Solves v (D L N) (Q q N) s b m n) {t : ℝ} (ht : t ∈ Icc s b)
    (k : Node N) (i : ι) : n t k i ∈ Icc (0:ℝ) 1 := by
  have hq (l : Node N) : 0 ≤ Q q N t l := by
    rw [← h.columns _ ht]
    exact Finset.sum_nonneg fun j _ ↦ h.nonneg _ ht _ j
  refine ⟨h.nonneg t ht k i,?_⟩
  calc
    n t k i ≤ ∑ j, n t k j :=
      Finset.single_le_sum (fun j _ ↦ h.nonneg t ht k j) (Finset.mem_univ i)
    _ = Q q N t k := h.columns _ ht k
    _ ≤ ∑ l, Q q N t l := Finset.single_le_sum (f := Q q N t)
      (fun l _ ↦ hq l) (Finset.mem_univ k)
    _ = 1 := P.Q_sum (Icc_subset_Icc hs hb ht)

end LSV.BernsteinGrid
