module

public import LSV.NormalMesh

@[expose] public section

/-!
# Lemma 6.1. An integrable envelope for sampled jumps

Doob's L² inequality and monotone convergence yield a single integrable
bound for the square of every increment in every dyadic partition.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval
namespace LSV.NormalStep

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {K : I → Ω → ℝ} {ℱ : Filtration I m}

def mx (K : I → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  partialSups (fun k ω ↦ ‖K (node n k) ω‖) (size n)

lemma le_mx (K : I → Ω → ℝ) (n : ℕ) {k : ℕ} (hk : k ≤ size n) (ω : Ω) :
    ‖K (node n k) ω‖ ≤ mx K n ω :=
  le_partialSups_of_le (fun i ω ↦ ‖K (node n i) ω‖) hk ω

lemma mx_nonneg (K : I → Ω → ℝ) (n : ℕ) (ω : Ω) : 0 ≤ mx K n ω :=
  (norm_nonneg _).trans (le_mx K n le_rfl ω)

lemma mx_mono (K : I → Ω → ℝ) : Monotone (mx K) := by
  apply monotone_nat_of_le_succ
  intro n
  apply partialSups_le_iff.mpr
  intro k hk ω
  have hk' : 2*k ≤ size (n+1) := by
    simpa [size, pow_succ, Nat.mul_comm] using Nat.mul_le_mul_left 2 hk
  simpa only [node_refine] using le_mx K (n+1) hk' ω

lemma mx_int (h2 : ∀ t, MemLp (K t) 2 P) (n : ℕ) :
    Integrable (fun ω ↦ (mx K n ω)^2) P := by
  have hl : MemLp (mx K n) 2 P := MemLp.partialSups fun j _ ↦ (h2 (node n j)).norm
  exact (memLp_two_iff_integrable_sq hl.aestronglyMeasurable).mp hl

lemma mx_cost [IsFiniteMeasure P] (hM : Martingale K ℱ P)
    (h2 : ∀ t, MemLp (K t) 2 P) (n : ℕ) :
    (∫ ω, (mx K n ω)^2 ∂P) ≤ 4 * ∫ ω, ‖K 1 ω‖^2 ∂P := by
  have hineq := (hM.comp (node_mono n)).integral_sq_partialSups_norm_le (size n)
    (h2 (node n (size n)))
  simpa only [mx, node_end] using hineq

theorem max_envelope [IsFiniteMeasure P] (hM : Martingale K ℱ P)
    (h2 : ∀ t, MemLp (K t) 2 P) :
    ∃ H : Ω → ℝ, Integrable H P ∧ (∀ ω, 0 ≤ H ω) ∧
    ∀ᵐ ω ∂P, ∀ n, (mx K n ω)^2 ≤ H ω := by
  let Z (n : ℕ) (ω : Ω) := ENNReal.ofReal ((mx K n ω)^2)
  have hm (n) : AEMeasurable (Z n) P := (mx_int h2 n).aemeasurable.ennreal_ofReal
  have hmono (ω) : Monotone (fun n ↦ Z n ω) :=
    fun n n' hn ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mx_nonneg K n ω)
      (mx_mono K hn ω) _)
  have hi : (∫⁻ ω, ⨆ n, Z n ω ∂P) ≠ ∞ := by
    rw [lintegral_iSup' hm (Eventually.of_forall hmono)]
    refine ne_of_lt (lt_of_le_of_lt (b := ENNReal.ofReal (4 * ∫ ω, ‖K 1 ω‖^2 ∂P))
      (iSup_le fun n ↦ ?_) ENNReal.ofReal_lt_top)
    unfold Z
    rw [← ofReal_integral_eq_lintegral_ofReal (mx_int h2 n)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mx_cost hM h2 n)
  have hm' : AEMeasurable (fun ω ↦ ⨆ n, Z n ω) P := .iSup hm
  refine ⟨_, integrable_toReal_of_lintegral_ne_top hm' hi, fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_lt_top' hm' hi] with ω hω n
  exact (ENNReal.toReal_ofReal (sq_nonneg _)).symm.le.trans
    (ENNReal.toReal_mono hω.ne (le_iSup (fun i ↦ Z i ω) n))

end LSV.NormalStep
