module

public import LSV.BernsteinReference
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# §5 and §7. Binomial concentration for the node marginals
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped unitInterval BoundedContinuousFunction
namespace LSV.BernsteinGrid

def onInterval (f : ℝ →ᵇ ℝ) : C(I, ℝ) :=
  ⟨fun t ↦ f t, f.continuous.comp continuous_subtype_val⟩

lemma bern_as_approx (f : ℝ →ᵇ ℝ) (N : ℕ) (u : I) :
    bern N u (fun k ↦ f (site N k)) = bernsteinApproximation N (onInterval f) u := by
  rw [bern_expand u.property.1 u.property.2, ← Fin.sum_univ_eq_sum_range,
      bernsteinApproximation.apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [bin_formula, bernstein_apply, smul_eq_mul, mul_comm]
  rfl

theorem point_approx (f : ℝ →ᵇ ℝ) (u : I) :
    Tendsto (fun N ↦ bern N u (fun k ↦ f (site N k))) atTop (𝓝 (f u)) := by
  simp only [bern_as_approx]
  exact (ContinuousMap.tendsto_iff_tendstoUniformly.1
    (bernsteinApproximation_uniform (onInterval f))).tendsto_at u

lemma bern_norm (f : ℝ →ᵇ ℝ) (N : ℕ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    ‖bern N u (fun k ↦ f (site N k))‖ ≤ ‖f‖ := by
  have hf (k : ℕ) : -‖f‖ ≤ f (site N k) ∧ f (site N k) ≤ ‖f‖ :=
    abs_le.1 (f.norm_coe_le_norm _)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(bern_const N u (-‖f‖)).symm.le.trans (bern_mono hu.1 hu.2 (fun k _ ↦ (hf k).1)),
    (bern_mono hu.1 hu.2 (fun k _ ↦ (hf k).2)).trans (bern_const N u ‖f‖).le⟩

/-- Exact binomial marginal against every bounded continuous test. -/
def NodeLaw (q qh : ProbabilityMeasure ℝ) (N : ℕ) : Prop :=
  ∀ f : ℝ →ᵇ ℝ, (∫ u, f u ∂(qh : Measure ℝ)) =
    ∑ k ∈ Finset.range (N+1), f (site N k) * mass (q : Measure ℝ) N k

theorem nodeLaw_limit {q : ProbabilityMeasure ℝ} {qh : ℕ → ProbabilityMeasure ℝ}
    (hq : ∀ᵐ u ∂(q : Measure ℝ), u ∈ Icc (0:ℝ) 1)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hm : ∀ n, NodeLaw q (qh n) (N n)) :
    Tendsto qh atTop (𝓝 q) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
  intro f
  let g := fun n (u : ℝ) ↦ bern (N n) u (fun k ↦ f (site (N n) k))
  have hg : Tendsto (fun n ↦ ∫ u, g n u ∂(q : Measure ℝ)) atTop
      (𝓝 (∫ u, f u ∂(q : Measure ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun n ↦ (bern_continuous _ _).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      exact hq.mono (fun _ hu ↦ bern_norm f _ hu)
    · filter_upwards [hq] with u hu
      exact (point_approx f ⟨u,hu⟩).comp hN
  exact hg.congr fun n ↦ (integrated_basis hq _ _).trans (hm n f).symm

end LSV.BernsteinGrid
