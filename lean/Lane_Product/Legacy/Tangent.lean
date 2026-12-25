/- Forward-window auxiliary proof.
   Its use in the main proof is restricted to the upper bound for the narrowly continuous
   cumulative functions in §8, not to the full Radon assertion in §3. -/
/-
§3.1. The slope used in the centering need not be identified with the
spacetime Lebesgue density N: its only other occurrence after recentering
is a multiple of <V>-z, which tends to zero. Thus no RN-derivative formula
for the monotone sections has to be postulated.
-/
module

public import Lane_Product.Legacy.ForwardScale
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section
open Filter Set
open scoped Topology
namespace LSV.ProductMeasure.Forward

/-- Uniform tangent error on the larger interval. -/
theorem tangent {S : ℝ → ℝ} {u d : ℝ} (hd : HasDerivAt S d u)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) (hp : ∀ k, 0 < h k)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ y : ℝ, |y-u| ≤ 3*h k →
      |S y - (S u + d*(y-u))| ≤ h k * ε := by
  have hs := hd.tendsto_slope.eventually
    (Metric.ball_mem_nhds _ (show 0 < ε/3 by positivity))
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hs)
  filter_upwards [hh.eventually (gt_mem_nhds (show 0 < δ/3 by positivity))] with k hk
  intro y hy
  by_cases he : y = u
  · subst y
    simpa using (mul_nonneg (hp k).le hε.le)
  have hm : dist (slope S u y) d < ε/3 :=
    Metric.mem_ball.mp (hnear (by rw [Real.dist_eq]; linarith) he)
  rw [Real.dist_eq,slope_def_field] at hm
  have hid : S y - (S u + d*(y-u)) = ((S y-S u)/(y-u) - d)*(y-u) := by
    rw [sub_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr he)]
    ring
  rw [hid,abs_mul]
  refine (mul_le_mul hm.le hy (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

/-- Convert spatial differentiability and shifted-convolution control
to the bound at the start of the forward time interval. -/
theorem tangent_bound {S : ℝ → ℝ} {u d ε h y : ℝ}
    (hy : |y-u| ≤ 3*h)
    (ht : ∀ w, |w-u| ≤ 3*h → |S w - (S u + d*(w-u))| ≤ h * ε) :
    |S y - S u| ≤ 3*|d| * h + h*ε := by
  have he : S y - S u = d*(y-u) + (S y - (S u + d*(y-u))) := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left hy (abs_nonneg d)).trans_eq (by ring)) (ht y hy)

/-- Closing with the *actual* density n in the target, and arbitrary
finite tangent d in all estimates. An ε-argument replaces selection
of measurable moduli of differentiability. -/
theorem close_slope {G N W a b : ℕ → ℝ} {g n z C d : ℝ}
    (hg : Tendsto G atTop (𝓝 g)) (hn : Tendsto N atTop (𝓝 n))
    (hw : Tendsto W atTop (𝓝 z)) (ha : Tendsto a atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0))
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
       G j-z*N j-d*(W j-z) ≤ ε^2/2+2*C*(4*|d|+ε+6*C*a j)*b j) :
    g ≤ n*z := by
  have h0 : Tendsto (fun j => G j-z*N j-d*(W j-z)) atTop (𝓝 (g-z*n)) := by
    simpa only [sub_self,mul_zero,sub_zero] using
      (hg.sub (hn.const_mul z)).sub ((hw.sub (tendsto_const_nhds (x := z))).const_mul d)
  have hlim (ε : ℝ) (hε : 0 < ε) : g-z*n ≤ ε^2/2 := by
    have h1 : Tendsto (fun j => ε^2/2+2*C*(4*|d|+ε+6*C*a j)*b j) atTop (𝓝 (ε^2/2)) := by
      simpa only [mul_zero,add_zero] using
        (tendsto_const_nhds (x := ε^2/2)).add
          ((((tendsto_const_nhds (x := 4*|d|+ε)).add
            (ha.const_mul (6*C))).const_mul (2*C)).mul hb)
    exact le_of_tendsto_of_tendsto h0 h1 (ht ε hε)
  obtain ⟨ε,_,hε,hε0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have he := ge_of_tendsto' ((hε0.pow 2).div_const 2) (fun k => hlim (ε k) (hε k))
  norm_num at he
  linarith

end LSV.ProductMeasure.Forward
