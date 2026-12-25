/-
§8, (denomApprox) with (gridconv) derived from the weak forward
equation. No strong or weak convergence of the occupations is
postulated here.  Time is rescaled to one as in §7.
-/
module

public import Lane_Rigidity.DenominatorGrid
public import Lane_Flux.GridConv

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.RigidityGrid
open BernsteinGrid RateControl Young

/-- α extended by clipping the state on the reference law's null set. -/
def active (R : Reference) : ST → ℝ := gridRate R.w hCoeff

theorem active_meas (R : Reference) : Measurable (active R) := gridRate_meas R.meas _

theorem active_nonneg (R : Reference) : ∀ x, 0 ≤ active R x :=
  gridRate_nn R.nn hCoeff_nonneg

theorem active_int (R : Reference) : Integrable (active R) R.law :=
  gridRate_int R.int _

theorem active_eq (R : Reference) :
    active R =ᵐ[R.law] (fun x => x.2 * R.w x) := by
  filter_upwards [occ_support R.hq R.support] with x hx
  exact congrArg (· * R.w x) (hCoeff_unit (Ioo_subset_Icc_self hx))

def refFlux (R : Reference) : Measure ST := weighted R.law (active R)

instance refFlux_finite (R : Reference) : IsFiniteMeasure (refFlux R) :=
  weighted_finite (active_int R) (active_nonneg R)

theorem refFlux_density (R : Reference) (hfp : WeakFP 1 R.q R.L) :
    refFlux R = weighted (spreadRect 1) (gridDensity R.law (spreadRect 1) R.w hCoeff) :=
  (fluxdensities zero_le_one R.support R.meas R.nn R.int hfp).lambda.symm

variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
  {p : (i : ℕ) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (p i)]
  {u a : (i : ℕ) → Ω i × ℝ → ℝ} {n : ℕ → ℕ}
  {R : Reference} {δ : ℝ} {g c : ST → ℝ} {mj : ℕ → ST → ℝ}

theorem denomApprox (hfp : WeakFP 1 R.q R.L)
    (hN : ∀ j, 0 < n j) (hn : Tendsto n atTop atTop)
    (hrow : ∀ j, R.Rows (p j) (n j) (u j) (a j))
    (hU : ∀ j, Measurable (u j)) (hA : ∀ j, Integrable (a j) ((p j).prod dt₁))
    (hδ : 0 < δ) (hm : ∀ j, Measurable (mj j)) (hf : ∀ j, Cellwise (n j) (mj j))
    (hl : TendstoInMeasure (refFlux R) mj atTop g)
    (hc : Continuous c) (hb : ∀ x, 0 ≤ c x ∧ c x ≤ 1 / δ) :
    Tendsto (fun j => ∫ w, a j w * |clippedInv δ (mj j (w.2,u j w)) - c (w.2,u j w)|
      ∂(p j).prod dt₁) atTop (𝓝 (∫ x, |clippedInv δ (g x) - c x| ∂refFlux R)) := by
  apply denomApprox_from_gridconv (μ := refFlux R) (α := active R)
    (H₀ := gridDensity R.law (spreadRect 1) R.w hCoeff)
    hN hn hrow hU hA rfl (refFlux_density R hfp) _ _ _ _ hδ hm hf hl hc hb
  · exact gridDensity_int R.meas R.nn R.int hCoeff
  · exact Eventually.of_forall (gridDensity_nn _ _ R.nn hCoeff_nonneg)
  · exact fun j => hGrid_int R.support R.meas R.nn R.int (hN j)
  · exact (hGrid_limit zero_le_one R.support R.meas R.nn R.int hfp).comp hn

/-- This is the simultaneous limiting identity used in (denomApprox). -/
theorem denomApprox_limit {E : Type*} [MeasurableSpace E] {P : Measure E} {U : E × ℝ → ℝ}
    (hU : Measurable U) (hP : (P.prod dt₁).map (fun x => (x.2,U x)) = R.law)
    (hδ : 0 < δ) (hg : Measurable g) (hc : Measurable c) :
    (∫ w, active R (w.2,U w) * |clippedInv δ (g (w.2,U w)) - c (w.2,U w)| ∂P.prod dt₁) =
      ∫ x, |clippedInv δ (g x) - c x| ∂refFlux R :=
  denom_limit_identity (measurable_snd.prodMk hU) hP (active_meas R) (active_int R)
    (Eventually.of_forall (active_nonneg R)) rfl hδ hg hc

end LSV.RigidityGrid
