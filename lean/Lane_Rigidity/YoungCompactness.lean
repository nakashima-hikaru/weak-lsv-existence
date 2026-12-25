/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
The auxiliary rigidity argument: subsequential Young-kernel compactness. The compact-space
argument is formulated for graph measures. Prokhorov's theorem on the
graph and disintegration supply the positive normalized functionals;
bounded continuous approximation then yields the paper's L¹ base tests.
This is a compactness proof, not an assumption that the row converges.
-/
module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open scoped BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal ProbabilityTheory Topology BoundedContinuousFunction

namespace LSV.Young
variable {X T : Type*} [MeasurableSpace X] [TopologicalSpace T] [MeasurableSpace T]

/-- Stable convergence against every integrable base test and every
bounded continuous test of the compactified state. -/
def Stable (μ : Measure X) (Z : ℕ → X → T) (K : Kernel X T) : Prop :=
  ∀ (g : X → ℝ), Integrable g μ → ∀ F : T →ᵇ ℝ,
    Tendsto (fun j => ∫ x, g x * F (Z j x) ∂μ) atTop
      (𝓝 (∫ x, g x * (∫ y, F y ∂K x) ∂μ))

section Expand
variable [TopologicalSpace X] [NormalSpace X] [BorelSpace X] {μ : Measure X}
  [IsFiniteMeasure μ] [μ.WeaklyRegular]

omit [TopologicalSpace X] [NormalSpace X] [BorelSpace X] [IsFiniteMeasure μ] [μ.WeaklyRegular] in
theorem change_base_test {f g u : X → ℝ} {B : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hu : Measurable u)
    (hb : ∀ x, ‖u x‖ ≤ B) :
    |(∫ x, f x * u x ∂μ) - (∫ x, g x * u x ∂μ)| ≤
      (∫ x, ‖f x - g x‖ ∂μ) * B := by
  have hu' : ∀ᵐ x ∂μ, ‖u x‖ ≤ B := Eventually.of_forall hb
  have hi := hf.mul_bdd hu.aestronglyMeasurable hu'
  have hj := hg.mul_bdd hu.aestronglyMeasurable hu'
  rw [← integral_sub hi hj, ← Real.norm_eq_abs, ← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (hi.sub hj).norm ((hf.sub hg).norm.mul_const B)
  intro x
  change ‖f x * u x - g x * u x‖ ≤ ‖f x - g x‖ * B
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)

omit [IsFiniteMeasure μ] in
theorem tests_dense (f : ℕ → X → ℝ) (u : X → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hfm : ∀ n, Measurable (f n)) (hum : Measurable u)
    (hfb : ∀ n x, ‖f n x‖ ≤ B) (hub : ∀ x, ‖u x‖ ≤ B)
    (h : ∀ g : X →ᵇ ℝ, Tendsto (fun j => ∫ x, g x * f j x ∂μ) atTop
      (𝓝 (∫ x, g x * u x ∂μ))) (g : X → ℝ) (hg : Integrable g μ) :
    Tendsto (fun j => ∫ x, g x * f j x ∂μ) atTop (𝓝 (∫ x, g x * u x ∂μ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hb' : 0 < 4*(B+1) := by linarith
  obtain ⟨v,hv,hvi⟩ := hg.exists_boundedContinuous_integral_sub_le (div_pos hε hb')
  have hd : (∫ x, ‖g x-v x‖ ∂μ) * B ≤ ε/4 := by
    have hle := (le_div_iff₀ hb').mp hv
    have hn : 0 ≤ ∫ x, ‖g x-v x‖ ∂μ := integral_nonneg (fun _ => norm_nonneg _)
    linarith
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((change_base_test hg hvi hum hub).trans hd)
  filter_upwards [(Metric.tendsto_nhds.mp (h v)) (ε/2) (half_pos hε)] with j hj
  obtain ⟨h₃,h₄⟩ := abs_le.mp ((change_base_test hg hvi (hfm j) (hfb j)).trans hd)
  rw [Real.dist_eq,abs_lt] at hj ⊢
  constructor <;> linarith
end Expand


end LSV.Young
