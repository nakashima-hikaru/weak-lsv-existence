/- Forward-window auxiliary proof.
   Its use in the main proof is restricted to the upper bound for the narrowly continuous
   cumulative functions in §8, not to the full Radon assertion in §3. -/
/-
§3.1, terminal deduction on an open rectangle. This isolates the
spacetime/Fubini step of the one-sided argument. In particular the
tangent need not be selected measurably: only the target inequality,
not the derivative of a parameter-dependent section, is fed back to
the product-space a.e. criterion.
-/
module

public import Lane_Product.Legacy.Tangent
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace LSV.ProductMeasure.Forward

abbrev Point := ℝ × ℝ

/-- The tested estimates on the countable scales of the chosen
subsequence. The implication allows the estimates to be used at every
affine tangent without choosing estimates on an uncountable null set. -/
def Windows (S g N V : Point → ℝ) (p : Point) : Prop :=
  ∃ (h G D W a b : ℕ → ℝ) (C : ℝ), (∀ k, 0 < h k) ∧
    Tendsto h atTop (𝓝 0) ∧ Tendsto G atTop (𝓝 (g p)) ∧
    Tendsto D atTop (𝓝 (N p)) ∧ Tendsto W atTop (𝓝 (V p)) ∧
    Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧
    ∀ d ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      (∀ y : ℝ, |y-p.2| ≤ 3*h k →
        |S (p.1,y) - (S p + d*(y-p.2))| ≤ h k * ε) →
      G k-V p*D k-d*(W k-V p) ≤ ε^2/2+2*C*(4*|d|+ε+6*C*a k)*b k

theorem close_window {S g N V : Point → ℝ} {p : Point}
    (hd : DifferentiableAt ℝ (fun u => S (p.1,u)) p.2)
    (hw : Windows S g N V p) :
    g p ≤ N p * V p := by
  obtain ⟨h,G,D,W,a,b,C,hp,hh,hg,hn,hv,ha,hb,ht⟩ := hw
  let d := deriv (fun u => S (p.1,u)) p.2
  apply close_slope (C := C) (d := d) hg hn hv ha hb
  intro ε hε
  filter_upwards [tangent hd.hasDerivAt hh hp hε,ht d ε hε] with k hk hk'
  exact hk' hk

theorem one_sided_of_windows {S g N V : Point → ℝ}
    {μ : Measure ℝ} {J : Set ℝ}
    (hs : ∀ᵐ t ∂μ, Monotone (fun u => S (t,u)))
    (hg : Measurable g) (hn : Measurable N) (hv : Measurable V)
    (hw : ∀ᵐ p ∂μ.prod (volume.restrict J), Windows S g N V p) :
    ∀ᵐ p ∂μ.prod (volume.restrict J), g p ≤ N p * V p := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hg (hn.mul hv))).mpr
  filter_upwards [Measure.ae_ae_of_ae_prod hw,hs] with t ht hmon
  filter_upwards [ht,ae_restrict_of_ae hmon.ae_differentiableAt] with u hu hd
  exact close_window hd hu

end LSV.ProductMeasure.Forward
