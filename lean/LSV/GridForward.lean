module

public import LSV.GridRates
public import LSV.SplitLinear

@[expose] public section

/-!
# §5. Linearization of the chain equation and uniqueness

Up to the existence of a chain with these rates, this identifies
its label-wise position law. No Markov-chain existence assumption
is hidden in the proof of the nonlinear ODE.
-/
noncomputable section
open MeasureTheory Filter Set
namespace LSV.BernsteinGrid.Block
open Split

variable {ι : Type*} [Fintype ι] {N : ℕ} (B : Block ι N)

/-- Column generator. The test for the exterior value at N+1
does not matter since the rate there is zero. -/
def generator (i : ι) (t : ℝ) (k l : Node N) : ℝ :=
  B.plus l i t * (single k (l.val+1) - single k l) +
  B.minus l i t * (single k (l.val-1) - single k l)

lemma generator_integrable (i : ι) : coInt (B.generator i) B.s B.b :=
  fun _k l ↦ (((B.plus_int l i).mul_const _).add ((B.minus_int l i).mul_const _)).integrableOn

theorem weighted_rates :
    ∀ᵐ t ∂volume.restrict (Icc B.s B.b), ∀ l i,
      B.n t l i * B.plus l i t = N * F (B.L t) N l * shares B.v (B.n t) i l ∧
      B.n t l i * B.minus l i t =
        (N * F (B.L t) N l + H (B.L t) N l) * shares B.v (B.n t) i l := by
  filter_upwards [B.simultaneous, ae_restrict_mem measurableSet_Icc] with t he ht
  intro l i
  rw [plus,minus,he,raw,jump_up_flux (B.positive ht l) B.mesh.1,
    jump_down_flux (B.positive ht l) B.mesh.1,inv_inv]
  exact ⟨rfl,rfl⟩

lemma contribution :
    ∀ᵐ t ∂volume.restrict (Icc B.s B.b), ∀ i k l,
      B.generator i t k l * B.n t l i =
        D B.L N t k l * fraction B.v (B.n t l) i := by
  filter_upwards [B.weighted_rates] with t he
  intro i k l
  obtain ⟨hl,hr⟩ := he l i
  rw [generator,mul_comm,mul_add,← mul_assoc,← mul_assoc,hl,hr]
  unfold shares D lap back
  ring

def slice (i : ι) (t : ℝ) (k : Node N) := B.n t k i

lemma slice_ac (i : ι) : AbsolutelyContinuousOnInterval (B.slice i) B.s B.b := by
  have h : LipschitzWith 1 (fun x : Node N → ι → ℝ ↦ fun k ↦ x k i) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k ↦
      (norm_le_pi_norm ((x-y) k) i).trans (norm_le_pi_norm (x-y) k)
  exact h.comp_absolutelyContinuousOnInterval B.solution.ac

theorem linear_deriv (i : ι) :
    ∀ᵐ t ∂volume.restrict (Icc B.s B.b),
      HasDerivAt (B.slice i) (action (B.generator i) t (B.slice i t)) t := by
  filter_upwards [B.solution.deriv,B.contribution] with t hd he
  apply hasDerivAt_pi.mpr
  intro k
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd k) i).congr_deriv
    (Finset.sum_congr rfl fun l _ ↦ (he i k l).symm)

theorem linear_forward (i : ι) :
    Forward (B.generator i) B.s B.b (fun k ↦ B.m k i) (B.slice i) := by
  rw [← B.solution.start]
  exact forward_of_AC B.le (B.generator_integrable i) (B.slice_ac i) (B.linear_deriv i)

theorem identify (i : ι) {p : ℝ → Node N → ℝ}
    (h : Forward (B.generator i) B.s B.b (fun k ↦ B.m k i) p) :
    ∀ t ∈ Icc B.s B.b, ∀ k, p t k = B.n t k i :=
  fun _ ht k ↦ congrFun (linear_unique B.le (B.generator_integrable i) h
    (B.linear_forward i) ht) k

theorem position_marginal {p : ι → ℝ → Node N → ℝ}
    (h : ∀ i, Forward (B.generator i) B.s B.b (fun k ↦ B.m k i) (p i)) :
    ∀ t ∈ Icc B.s B.b, ∀ k, ∑ i, p i t k = Q B.q N t k := by
  intro t ht k
  exact (Finset.sum_congr rfl (fun i _ ↦ B.identify i (h i) t ht k)).trans
    (B.solution.columns t ht k)

end LSV.BernsteinGrid.Block
