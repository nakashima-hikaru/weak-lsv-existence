module

public import LSV.SplitEvolution

@[expose] public section

/-! # §5. Uncut nonlinear evolution on a finite node set -/
noncomputable section
open MeasureTheory Filter Set
namespace LSV.Split
variable {κ ι : Type*} [Fintype κ] [Fintype ι]

def weight (v n : ι → ℝ) := ∑ i, v i * n i

def fraction (v n : ι → ℝ) (i : ι) := v i * n i / weight v n

def original (v : ι → ℝ) (D : ℝ → κ → κ → ℝ) (t : ℝ) (n : κ → ι → ℝ)
    (k : κ) (i : ι) := ∑ l, D t k l * fraction v (n l) i

structure Solves (v : ι → ℝ) (D : ℝ → κ → κ → ℝ) (Q : ℝ → κ → ℝ) (s b : ℝ)
    (m : κ → ι → ℝ) (n : ℝ → κ → ι → ℝ) : Prop where
  start : n s = m
  ac : AbsolutelyContinuousOnInterval n s b
  nonneg : ∀ t ∈ Icc s b, 0 ≤ n t
  columns : ∀ t ∈ Icc s b, ∀ k, ∑ i, n t k i = Q t k
  positive : ∀ t ∈ Icc s b, ∀ k, 0 < weight v (n t k)
  deriv : ∀ᵐ t ∂volume.restrict (Icc s b), HasDerivAt n (original v D t (n t)) t

variable {D : ℝ → κ → κ → ℝ} {Q : ℝ → κ → ℝ} {s b : ℝ}
  {r : Labels ι} {m : κ → ι → ℝ} {n : ℝ → κ → ι → ℝ}

namespace Reference
variable (R : Reference D Q s b) (I : Initial r Q s b m)
include R I

theorem unmodified : Solves r.v D Q s b m (R.run r m) := by
  refine ⟨R.start _ _, R.runAC _ _, fun _ ht ↦ R.positiveCone I ht,
    fun _ ht ↦ R.columns I ht, fun _ ht k ↦ r.cp.trans_le (R.normalizer I ht k), ?_⟩
  filter_upwards [R.runDeriv r m,ae_restrict_mem measurableSet_Icc] with t hd ht
  apply hd.congr_deriv
  funext k i
  exact Finset.sum_congr rfl fun l _ ↦ congrArg (D t k l * ·)
    (r.frac_original (R.uncut I ht l) (R.positiveCone I ht l) i)

theorem unique (hn : Solves r.v D Q s b m n) : EqOn n (R.run r m) (Icc s b) := by
  have h := r.caratheodory R.le R.integrable
  have hc := hn.ac.continuousOn.mono Icc_subset_uIcc
  refine h.eqOn_forwardSol_of_eq_add_intervalIntegral hc ?_
  have hder : ∀ᵐ t ∂volume.restrict (Icc s b), HasDerivAt n (r.field D t (n t)) t := by
    filter_upwards [hn.deriv,ae_restrict_mem measurableSet_Icc] with t hd ht
    apply hd.congr_deriv
    funext k i
    refine Finset.sum_congr rfl fun l _ ↦ congrArg (D t k l * ·) ?_
    refine (r.frac_original ?_ (hn.nonneg t ht l) i).symm
    apply r.cut_off
    rw [hn.columns t ht]
    exact I.lower t ht l
  have he := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    R.le (h.integrableOn_comp hc)).mp ⟨hn.ac,hder⟩
  rw [hn.start] at he
  exact he

end Reference

theorem exists_unique_split {v : ι → ℝ} (hv : ∀ i, 0 < v i) (i₀ : ι)
    (R : Reference D Q s b) {q : ℝ} (hq : 0 < q)
    (hq' : ∀ t ∈ Icc s b, ∀ k, q ≤ Q t k) (hm : 0 ≤ m)
    (hm' : ∀ k, ∑ i, m k i = Q s k) :
    ∃ n : ℝ → κ → ι → ℝ, Solves v D Q s b m n ∧
      ∀ n', Solves v D Q s b m n' → EqOn n' n (Icc s b) := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ v
    (Finset.univ_nonempty_iff.mpr ⟨i₀⟩)
  let r : Labels ι := ⟨v, i₀, v j * q, hv, mul_pos (hv j) hq⟩
  have I : Initial r Q s b m :=
    ⟨fun t ht k i ↦ mul_le_mul (hj i (Finset.mem_univ _)) (hq' t ht k) hq.le (hv i).le,hm,hm'⟩
  exact ⟨R.run r m, R.unmodified I, fun _ hn ↦ R.unique I hn⟩

end LSV.Split
