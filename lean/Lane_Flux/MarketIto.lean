module

public import Lane_Identification.LiftCalculus
public import Lane_Flux.ChartDerivatives
public import Lane_Flux.MarketChart

@[expose] public section

/-!
# §2. The bounded-coordinate Itô equation on the given market

The finite-horizon input is the actual log-forward SDE of the target,
with preceding-block stochastic sums. The bridge extends only the
Brownian tail and is converted back to the original basis.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement LSV.Coordinates
open LSV.Identification
open scoped ENNReal NNReal
namespace LSV.BernsteinGrid

variable {d r : ℕ} {D : Data d r}

def refDrift (M : Market D) : Proc M.S ℝ := fun t ω ↦ -marketAlpha D (t,marketU M t ω)
def refSigma (M : Market D) : Proc M.S ℝ :=
  fun t ω ↦ √((1-marketU M t ω) * marketAlpha D (t,marketU M t ω))

lemma refSigma_sq (M : Market D) (t : ℝ) (ω : M.S.Ω) :
    refSigma M t ω ^ 2 = (1-marketU M t ω) * marketAlpha D (t,marketU M t ω) :=
  Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr (marketU_mem M t ω).2.le) (marketAlpha_nn _ _))

lemma phi_ito_drift (D : Data d r) (t x : ℝ) :
    deriv phi x * (-(D.c (t,x))^2 / 2) +
      (1/2:ℝ) * deriv (deriv phi) x * D.c (t,x)^2 = -marketAlpha D (t,phi x) := by
  rw [phi_d,phi_dd,marketAlpha_phi,LSV.Product.alphaInterior]
  ring

lemma phi_ito_diff (D : Data d r) (t x : ℝ) :
    deriv phi x * D.c (t,x) = √((1-phi x)*marketAlpha D (t,phi x)) := by
  rw [phi_d,marketAlpha_phi]
  simpa only [Real.sqrt_one,mul_one] using
    diffusion (interior x) (D.c_nonneg (t,x)) zero_le_one

theorem referenceU_lift (M : Market D) :
    LiftIto M.S D.T (marketU M) M.W (refDrift M) (refSigma M) := by
  have hX : LiftIto M.S D.T M.X M.W
      (fun t ω ↦ -(D.c (t,M.X t ω))^2 / 2) (fun t ω ↦ D.c (t,M.X t ω)) :=
    (finite_of_scalar M.equation).half D.hT.le M.noise M.equation.paths M.equation.paths
      (a := fun z ↦ -(D.c z)^2 / 2) ((D.cm.pow_const 2).neg.div_const 2) D.cm
  have h := hX.comp D.hT.le isOpen_univ phi_smooth.contDiffOn phi_continuous.measurable
    (ae_of_all _ fun _ _ _ ↦ mem_univ _)
  simp only [phi_ito_drift,phi_ito_diff] at h
  exact h

theorem referenceU (M : Market D) :
    FiniteEquation M.S D.T (marketU M) M.W (refDrift M) (refSigma M) :=
  (referenceU_lift M).toFinite D.hT.le M.noise

def refCost (M : Market D) : Proc M.S ℝ :=
  fun t ω ↦ ((1 + 3 * marketU M t ω)/(8*√(marketU M t ω))) *
    marketWgt D (t,marketU M t ω)

lemma refCost_nn (M : Market D) (t : ℝ) (ω : M.S.Ω) : 0 ≤ refCost M t ω := by
  have h := (marketU_mem M t ω).1
  exact mul_nonneg (by positivity) (marketWgt_nn _ _)

lemma refCost_control (M : Market D) (t : ℝ) (ω : M.S.Ω) :
    marketWgt D (t,marketU M t ω) ≤ 8 * refCost M t ω :=
  sqrtDrift_cost (marketU_mem M t ω) (marketWgt_nn _ _)

lemma reference_sqrt_lift (M : Market D) :
    LiftIto M.S D.T (fun t ω ↦ √(marketU M t ω)) M.W
      (fun t ω ↦ -refCost M t ω)
      (fun t ω ↦ deriv Real.sqrt (marketU M t ω) * refSigma M t ω) := by
  have h := (referenceU_lift M).comp D.hT.le isOpen_Ioi sqrt_c2
    Real.continuous_sqrt.measurable (ae_of_all _ (fun ω t _ ↦ (marketU_mem M t ω).1))
  have he (t : ℝ) (ω : M.S.Ω) :
      deriv Real.sqrt (marketU M t ω) * refDrift M t ω +
        (1/2:ℝ) * deriv (deriv Real.sqrt) (marketU M t ω) * refSigma M t ω ^ 2 =
        -refCost M t ω := by
    rw [refSigma_sq,refDrift,marketAlpha,sqrtDrift (marketU_mem M t ω).1,refCost,neg_mul]
  simp only [he] at h
  exact h

lemma reference_test_lift (M : Market D) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    LiftIto M.S D.T (fun t ω ↦ f (marketU M t ω)) M.W
      (fun t ω ↦ marketWgt D (t,marketU M t ω) * gen f (marketU M t ω))
      (fun t ω ↦ deriv f (marketU M t ω) * refSigma M t ω) := by
  have h := (referenceU_lift M).comp D.hT.le isOpen_univ hf.contDiffOn
    hf.continuous.measurable (ae_of_all _ fun _ _ _ ↦ mem_univ _)
  have he (t : ℝ) (ω : M.S.Ω) :
      deriv f (marketU M t ω) * refDrift M t ω +
        (1/2:ℝ) * deriv (deriv f) (marketU M t ω) * refSigma M t ω ^ 2 =
        marketWgt D (t,marketU M t ω) * gen f (marketU M t ω) := by
    rw [refSigma_sq,refDrift,marketAlpha]
    exact gen_ito _ _ _
  simp only [he] at h
  exact h

end LSV.BernsteinGrid
