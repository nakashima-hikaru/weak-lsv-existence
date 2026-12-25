module

public import LSV.SplitAC
public import LSV.SplitField

@[expose] public section

/-!
# §5. Construction with fixed labels, removal of the modification

Signed auxiliary solutions are used only up to recovery of Q. In
particular there is no circular appeal to nonnegative masses when
showing that the denominators exceed the cutoff.
-/

noncomputable section
open MeasureTheory Filter Set
namespace LSV.Split
variable {κ ι : Type*} [Fintype κ] [Fintype ι]

structure Reference (D : ℝ → κ → κ → ℝ) (Q : ℝ → κ → ℝ) (s b : ℝ) : Prop where
  le : s ≤ b
  integrable : coInt D s b
  offdiag : ∀ᵐ t ∂volume.restrict (Icc s b), ∀ k l, k ≠ l → 0 ≤ D t k l
  ac : ∀ k, AbsolutelyContinuousOnInterval (fun t ↦ Q t k) s b
  deriv : ∀ᵐ t ∂volume.restrict (Icc s b), ∀ k,
    HasDerivAt (fun x ↦ Q x k) (∑ l, D t k l) t

structure Initial (r : Labels ι) (Q : ℝ → κ → ℝ) (s b : ℝ) (m : κ → ι → ℝ) : Prop where
  lower : ∀ t ∈ Icc s b, ∀ k i, r.c ≤ r.v i * Q t k
  nonneg : 0 ≤ m
  sum : ∀ k, ∑ i, m k i = Q s k

variable {D : ℝ → κ → κ → ℝ} {Q : ℝ → κ → ℝ} {s b : ℝ}
  {r : Labels ι} {m : κ → ι → ℝ}

namespace Reference
variable (R : Reference D Q s b)

def run (r : Labels ι) (m : κ → ι → ℝ) :=
  (r.caratheodory R.le R.integrable).forwardSol m

include R

lemma start (r : Labels ι) (m : κ → ι → ℝ) : R.run r m s = m :=
  (r.caratheodory R.le R.integrable).forwardSol_initial m

lemma runAC (r : Labels ι) (m : κ → ι → ℝ) :
    AbsolutelyContinuousOnInterval (R.run r m) s b :=
  (r.caratheodory R.le R.integrable).absolutelyContinuousOnInterval_forwardSol m

lemma runDeriv (r : Labels ι) (m : κ → ι → ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc s b),
      HasDerivAt (R.run r m) (r.field D t (R.run r m t)) t :=
  (r.caratheodory R.le R.integrable).ae_hasDerivAt_forwardSol m

variable (I : Initial r Q s b m)

include I

theorem columns {t : ℝ} (ht : t ∈ Icc s b) (k : κ) :
    ∑ i, R.run r m t k i = Q t k := by
  refine ac_equal (ac_finsetSum Finset.univ (fun i x ↦ R.run r m x k i)
    (fun i ↦ ac_cell (R.runAC r m) k i)) (R.ac k) ?_ ?_ ht
  · simp only [R.start,I.sum]
  · filter_upwards [R.runDeriv r m,R.deriv] with t hd hq
    refine ⟨∑ i, r.field D t (R.run r m t) k i, ?_, ?_⟩
    · exact HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp hd k) i
    · rw [r.field_sum]
      exact hq k

theorem uncut {t : ℝ} (ht : t ∈ Icc s b) (k : κ) : r.c ≤ r.z (R.run r m t k) := by
  apply r.cut_off
  rw [R.columns I ht]
  exact I.lower t ht k

theorem positiveCone {t : ℝ} (ht : t ∈ Icc s b) : 0 ≤ R.run r m t := by
  intro k i
  refine nonnegative (ac_cell (R.runAC r m) k i) ?_ ?_ t ht
  · rw [R.start]
    exact I.nonneg k i
  · filter_upwards [R.runDeriv r m,R.offdiag,ae_restrict_mem measurableSet_Icc]
      with u hd hD hu
    refine ⟨_,hasDerivAt_pi.mp (hasDerivAt_pi.mp hd k) i,fun hneg ↦ ?_⟩
    refine Finset.sum_nonneg fun l _ ↦ ?_
    by_cases he : k = l
    · subst l
      rw [r.frac_neg (R.uncut I hu k) hneg.le, mul_zero]
    · exact mul_nonneg (hD k l he) (r.frac_01 _ _).1

theorem mass_le {t : ℝ} (ht : t ∈ Icc s b) (k : κ) (i : ι) :
    R.run r m t k i ≤ Q t k := by
  rw [← R.columns I ht k]
  exact Finset.single_le_sum (f := R.run r m t k)
    (fun j _ ↦ R.positiveCone I ht k j) (Finset.mem_univ i)

theorem normalizer {t : ℝ} (ht : t ∈ Icc s b) (k : κ) :
    r.c ≤ ∑ i, r.v i * R.run r m t k i := by
  rw [← r.z_eq (show 0 ≤ R.run r m t k from R.positiveCone I ht k)]
  exact R.uncut I ht k

end Reference
end LSV.Split
