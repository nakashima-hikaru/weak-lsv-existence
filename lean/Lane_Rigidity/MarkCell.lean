/-
Section 8. Marginal estimate for the biased mark:
the spread cell integral with full endpoint cells is exactly the
prelimit rate times the observed label. Replacing the moving
reference by λ costs at most the L¹ error of hGrid.
-/
module

public import Lane_Rigidity.ObservedGrid
public import Lane_Rigidity.MarkProbes
public import Lane_Product.ObservedKernel

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology unitInterval

namespace LSV.GridKernel
open Young BernsteinGrid RigidityGrid RateControl RateApprox GridStop ProductMeasure

open ProductMeasure.Spread

theorem avg_const_one {N : ℕ} (hn : 0 < N) (t : ℝ) (i : Node N) :
    avg (fun _ => 1) t i = 1 := by
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  rw [avg,setIntegral_const,smul_eq_mul,mul_one,cell_length hn (Nat.le_of_lt_succ i.isLt)]
  exact mul_inv_cancel₀ hn'.ne'

variable {κ ι : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {N : ℕ} {R : Reference} {G : Blocks R N κ ι}
  {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
  {v d : E × ℝ → ℝ} (W : Observed G P v d)
  {f : V → ℝ}

include W in
theorem mark_cell (hN : 0 < N) (hd : Integrable d (P.prod dt₁))
    (hm : Measurable v) (hp : ∀ w, 0 < v w) (hf : UnitRow f) :
    (∫ x, hGrid N R.L x * kernelTest (biasKernel (row G)) f x ∂spreadRect 1) =
      ∫ w, d w * f (positive (v w)) ∂P.prod dt₁ := by
  let Vj : ℝ × E → V := (positive ∘ v) ∘ Prod.swap
  have hu : Measurable Vj := (positive_meas.comp hm).comp measurable_swap
  have he : ∀ᵐ w ∂P.prod dt₁, (Vj w.swap).val = v w :=
    Eventually.of_forall fun w => positive_value (hp w)
  have hc := (kernel_charges W hf hu he).2
  have hon : ProductMeasure.UnitTest (fun _ : ST => (1:ℝ)) :=
    ⟨measurable_const,fun _ => by simp⟩
  have hr := hc.represents hN (W.know.comp measurable_swap) hd.swap
    (hGrid_int R.support R.meas R.nn R.int hN) (hf.comp hu) (test_unit _ hf) _ hon
  rw [gridH_pair] at hr
  simp only [cellAverage,avg_const_one hN,one_mul] at hr
  exact hr.trans (integral_prod_swap (fun w => d w * f (positive (v w))))

def cellError (R : Reference) (N : ℕ) :=
  ∫ x, |hGrid N R.L x - gridDensity R.law (spreadRect 1) R.w hCoeff x| ∂spreadRect 1

theorem cellError_limit (hfp : WeakFP 1 R.q R.L) :
    Tendsto (cellError R) atTop (𝓝 0) :=
  hGrid_limit zero_le_one R.support R.meas R.nn R.int hfp

include W in
theorem mark_bridge (hfp : WeakFP 1 R.q R.L) (hN : 0 < N) (hd : Integrable d (P.prod dt₁))
    (hm : Measurable v) (hp : ∀ w, 0 < v w) (hf : UnitRow f) :
    (∫ x, kernelTest (biasKernel (row G)) f x ∂refFlux R) ≤
      (∫ w, d w * f (positive (v w)) ∂P.prod dt₁) + cellError R N := by
  have hx := test_unit (biasKernel (row G)) hf
  have hb : ∀ x, |kernelTest (biasKernel (row G)) f x| ≤ 1 := by
    intro x
    rw [← Real.norm_eq_abs]
    exact hx.norm_le x
  have hl := weight_gap (gridDensity_int (μ := spreadRect 1) R.meas R.nn R.int hCoeff)
    (Eventually.of_forall (gridDensity_nn _ _ R.nn hCoeff_nonneg)) (refFlux_density R hfp)
    (hGrid_int R.support R.meas R.nn R.int hN) hx.measurable hb
  rw [mark_cell W hN hd hm hp hf,one_mul] at hl
  rw [abs_sub_comm] at hl
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hl)

variable {Z : Type*} [MeasurableSpace Z] {qZ : Measure Z} [IsFiniteMeasure qZ]
  {B : E → Z}

theorem mark_base (S : Steps qZ) (j : ℕ) (hb : MeasurePreserving B P qZ) (hf : UnitRow f) :
    (∫ w, f (positive (stepAt S j B w)) ∂P.prod dt₁) =
      ∫ p, f (positive (S.step j p.2 p.1)) ∂(timeVol 1).prod qZ := by
  let u : Z × ℝ → ℝ := fun p => f (positive (S.step j p.1 p.2))
  have hm : Measurable u := hf.measurable.comp (positive_meas.comp (S.measurable_step j))
  have hb' := hb.prod (MeasurePreserving.id dt₁)
  have eq : (∫ w, f (positive (stepAt S j B w)) ∂P.prod dt₁) = ∫ p, u p ∂qZ.prod dt₁ := by
    rw [← hb'.map_eq,integral_map hb'.measurable.aemeasurable hm.aestronglyMeasurable]
    rfl
  exact eq.trans (integral_prod_swap u).symm

end LSV.GridKernel
