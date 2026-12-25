module

public import LSV.NormalStopped

@[expose] public section

/-!
# Lemma 6.1. Expected cost and the exceptional set
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.NormalStep

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {K : I → Ω → ℝ} {ℱ : Filtration I m} {s t : I} {e : ℝ}

omit [IsProbabilityMeasure P] in
lemma SmallJumps.meas_good (J : SmallJumps K ℱ P e) (n k : ℕ) :
    MeasurableSet[ℱ (node n k)] (good K e n k) := by
  induction k with
  | zero => simp [good]
  | succ k ih =>
    have h := ℱ.mono (node_mono n (Nat.le_succ k))
    have hs := (J.mart.1 (node n k)).mono h
    have ht := J.mart.1 (node n (k+1))
    have hm : Measurable[ℱ (node n (k+1))] (fun ω ↦ ‖inc K n k ω‖) :=
      (ht.sub hs).norm.measurable
    rw [show good K e n (k+1) = good K e n k ∩ {ω | |inc K n k ω| ≤ 2 * e}
      from Set.ext (next_good K e n k)]
    exact (h _ ih).inter (measurableSet_le hm measurable_const)

lemma SmallJumps.fee_int (J : SmallJumps K ℱ P e) (θ : ℝ) (n k : ℕ) :
    Integrable (fee θ K e n k) P := by
  have hi := (J.sq (node n (k+1))).sub (J.sq (node n k))
  have hs := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi
  exact (hs.const_mul _).add (integrable_const _)

lemma SmallJumps.fee_cost (J : SmallJumps K ℱ P e) (θ : ℝ) {n k : ℕ} (hk : k < size n) :
    (∫ ω, fee θ K e n k ω ∂P) =
      8 * |θ|^3 * e * h n + 3 * θ^4 * h n ^2 := by
  have hi := (J.sq (node n (k+1))).sub (J.sq (node n k))
  have hs := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi
  have hs' : Integrable (fun ω ↦ (inc K n k ω)^2) P := hs
  unfold fee
  rw [integral_add (hs'.const_mul _) (integrable_const _), integral_const_mul]
  unfold inc
  rw [J.isometry (node_mono n (Nat.le_succ k)), node_step hk]
  simp

lemma SmallJumps.total_cost (J : SmallJumps K ℱ P e) (θ : ℝ) (n : ℕ) :
    Integrable (total θ K e n (size n)) P ∧
    (∫ ω, total θ K e n (size n) ω ∂P) =
      8 * |θ|^3 * e + 3 * θ^4 * h n := by
  have hi := fun k (_ : k ∈ Finset.range (size n)) ↦ J.fee_int θ n k
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  unfold total
  rw [integral_finsetSum _ hi]
  calc
    _ = ∑ _k ∈ Finset.range (size n), (8 * |θ|^3 * e * h n + 3 * θ^4 * h n ^2) :=
      Finset.sum_congr rfl fun _ hk ↦ J.fee_cost θ (Finset.mem_range.mp hk)
    _ = (8 * |θ|^3 * e + 3 * θ^4 * h n) * ((size n : ℝ) * h n) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    _ = _ := by rw [mass, mul_one]

lemma SmallJumps.account_mean (J : SmallJumps K ℱ P e) (θ : ℝ) (n k : ℕ) :
    Integrable (account θ K e n k) P ∧
    (∫ ω, account θ K e n k ω ∂P) = Complex.exp (-(θ:ℂ)^2 / 2) := by
  have hk' (i : ℕ) : Integrable (predict θ K e n i) P ∧
      (∫ ω, predict θ K e n i ω ∂P) = 0 :=
    J.bet_zero (node_mono n (Nat.le_succ i)) θ (J.meas_good n i)
  have hI := fun i (_ : i ∈ Finset.range k) ↦ (hk' i).1
  have hS : (fun ω ↦ heat θ 0 (K 0 ω)) =ᵐ[P] fun _ ↦ Complex.exp (-(θ:ℂ)^2 / 2) := by
    filter_upwards [J.start] with ω hω
    rw [hω,heat_zero]
  have hL := (integrable_const _).congr hS.symm
  refine ⟨hL.add (integrable_finsetSum _ hI), ?_⟩
  unfold account
  rw [integral_add hL (integrable_finsetSum _ hI), integral_congr_ae hS,
    integral_finsetSum _ hI, Finset.sum_eq_zero (fun i _ ↦ (hk' i).2)]
  simp

def penalty (K : I → Ω → ℝ) (e : ℝ) (H : Ω → ℝ) (n : ℕ) :=
  (good K e n (size n))ᶜ.indicator H

omit [IsProbabilityMeasure P] in
lemma SmallJumps.penalty_meas (J : SmallJumps K ℱ P e) {H : Ω → ℝ} (hI : Integrable H P)
    (n : ℕ) : Integrable (penalty K e H n) P :=
  hI.indicator ((ℱ.le _ _ (J.meas_good n _)).compl)

omit [IsProbabilityMeasure P] in
lemma SmallJumps.penalty_zero (J : SmallJumps K ℱ P e) (he : 0 < e)
    {H : Ω → ℝ} (hI : Integrable H P) :
    Tendsto (fun n ↦ ∫ ω, penalty K e H n ω ∂P) atTop (𝓝 0) := by
  rw [← integral_zero Ω ℝ (μ := P)]
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖H ω‖)
    (fun n ↦ (J.penalty_meas hI n).aestronglyMeasurable) hI.norm ?_ ?_
  · intro n
    exact Eventually.of_forall fun ω ↦ norm_indicator_le_norm_self _ _
  · filter_upwards [J.paths, J.jumps] with ω hc hj
    apply tendsto_const_nhds.congr'
    filter_upwards [small_steps he hc hj] with n hn
    have hg : ω ∈ good K e n (size n) := hn
    exact (indicator_of_notMem (notMem_compl_iff.mpr hg) H).symm

end LSV.NormalStep
