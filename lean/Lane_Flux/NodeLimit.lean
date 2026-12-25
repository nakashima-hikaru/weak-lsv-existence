module

public import Lane_Flux.GridCS
public import LSV.BernsteinIntegral
public import LSV.BernsteinLimit
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

@[expose] public section

/-!
# §5. Space-time Bernstein test limits

Tests may depend on time. Integrating the exact basis masses against
Lebesgue measure turns a node sum into a Bernstein test of the same kind.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace LSV.BernsteinGrid

abbrev ST := ℝ × ℝ

abbrev timeVol (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)

abbrev unitVol := timeVol 1

abbrev rectVol (T : ℝ) := (timeVol T).prod unitVol

lemma unitVol_support : ∀ᵐ u ∂unitVol, u ∈ Icc (0:ℝ) 1 :=
  (ae_restrict_mem measurableSet_Ioc).mono (fun _ hu ↦ Ioc_subset_Icc_self hu)

lemma rectVol_support (T : ℝ) : ∀ᵐ x ∂rectVol T, x.2 ∈ Icc (0:ℝ) 1 := by
  exact Measure.quasiMeasurePreserving_snd.ae unitVol_support

/-- Test a time-dependent function at the genuine grid nodes. -/
def nodeTest (N : ℕ) (f : ST → ℝ) (x : ST) : ℝ :=
  bern N x.2 (fun k ↦ f (x.1,site N k))

lemma bern_joint (N : ℕ) (f : ℕ → ST → ℝ) (hf : ∀ k, Continuous (f k)) :
    Continuous (fun x : ST ↦ bern N x.2 (fun k ↦ f k x)) := by
  induction N generalizing f with
  | zero => exact hf 0
  | succ N ih =>
    simp only [bern]
    exact ((continuous_const.sub continuous_snd).mul (ih f hf)).add
      (continuous_snd.mul (ih (fun k ↦ f (k+1)) (fun k ↦ hf (k+1))))

lemma nodeTest_continuous (N : ℕ) {f : ST → ℝ} (hf : Continuous f) :
    Continuous (nodeTest N f) :=
  bern_joint _ (fun k x ↦ f (x.1,site N k))
    (fun _ ↦ hf.comp (continuous_fst.prodMk continuous_const))

def fixTime (f : ST →ᵇ ℝ) (t : ℝ) : ℝ →ᵇ ℝ :=
  f.compContinuous ⟨fun u ↦ (t,u), continuous_const.prodMk continuous_id⟩

lemma nodeTest_bound (N : ℕ) (f : ST →ᵇ ℝ) {x : ST}
    (hx : x.2 ∈ Icc (0:ℝ) 1) : ‖nodeTest N f x‖ ≤ ‖f‖ :=
  (bern_norm (fixTime f x.1) N hx).trans
    ((BoundedContinuousFunction.norm_le (norm_nonneg f)).2
      (fun u ↦ f.norm_coe_le_norm (x.1,u)))

lemma nodeTest_point (f : ST →ᵇ ℝ) {x : ST} (hx : x.2 ∈ Icc (0:ℝ) 1) :
    Tendsto (fun N ↦ nodeTest N f x) atTop (𝓝 (f x)) :=
  point_approx (fixTime f x.1) ⟨x.2,hx⟩

variable {ν : Measure ST} [IsFiniteMeasure ν]

lemma nodeTest_int (hν : ∀ᵐ x ∂ν, x.2 ∈ Icc (0:ℝ) 1)
    (N : ℕ) (f : ST →ᵇ ℝ) : Integrable (nodeTest N f) ν :=
  (integrable_const ‖f‖).mono' (nodeTest_continuous N f.continuous).aestronglyMeasurable
      (hν.mono fun _ hx ↦ nodeTest_bound N f hx)

theorem nodeTest_limit (hν : ∀ᵐ x ∂ν, x.2 ∈ Icc (0:ℝ) 1)
    (f : ST →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ x, nodeTest N f x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) := by
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ (nodeTest_continuous n f.continuous).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ hν.mono fun _ hx ↦ nodeTest_bound n f hx)
    (hν.mono fun _ hx ↦ nodeTest_point f hx)

def coeffTest : ST →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun p ↦ rootCoeff p.2, rootCoeff_continuous.comp continuous_snd⟩ 1 (by
      intro x y
      rw [Real.dist_eq,abs_sub_le_iff]
      change rootCoeff x.2 - rootCoeff y.2 ≤ 1 ∧ rootCoeff y.2 - rootCoeff x.2 ≤ 1
      constructor <;> linarith [rootCoeff_nonneg x.2,rootCoeff_nonneg y.2,
        rootCoeff_le x.2,rootCoeff_le y.2])

theorem unit_node_identity {N : ℕ} (hN : 0 < N) (f : ST → ℝ) (t : ℝ) :
    (1 + (N:ℝ)⁻¹) * (∫ u, nodeTest N f (t,u) ∂unitVol) =
      ∑ k ∈ Finset.range (N+1), (N:ℝ)⁻¹ * f (t,site N k) := by
  simp only [nodeTest]
  rw [integrated_basis unitVol_support, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have ht := bin_integral (n := N) (k := k) (Nat.le_of_lt_succ (Finset.mem_range.1 hk))
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
  change (1 + (N:ℝ)⁻¹) * (f (t, site N k) * (∫ u in Ioc (0:ℝ) 1, bin N u k)) = _
  rw [ht]
  field_simp

theorem unit_node_limit (T : ℝ) (f : ST →ᵇ ℝ) :
    Tendsto (fun N : ℕ ↦ (1 + (N:ℝ)⁻¹) * (∫ x, nodeTest N f x ∂rectVol T)) atTop
      (𝓝 (∫ x, f x ∂rectVol T)) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa using ((tendsto_const_nhds (x := (1:ℝ))).add hinv).mul
    (nodeTest_limit (rectVol_support T) f)

end LSV.BernsteinGrid
