module

public import Lane_Product.ObservedSlice
public import Lane_Rigidity.BlockMean

@[expose] public section

/-!
# §8. The realized label and both conditional kernels.
-/
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal ProbabilityTheory
namespace LSV.ProductMeasure.Spread
open BernsteinGrid Coarse RateControl Young

variable {κ ι : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {N : ℕ} {R : RateControl.Reference} {G : Blocks R N κ ι}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {v d : Ω × ℝ → ℝ} (H : Observed G P v d)
  {z : ℝ × Ω → ℝ} {r p : ST → ℝ}

theorem kernel_unit {X : Type*} [MeasurableSpace X] (K : Kernel X V)
    [IsMarkovKernel K] {f : V → ℝ} (hf : UnitRow f) :
    UnitRow (kernelTest K f) := by
  refine ⟨(hf.measurable.stronglyMeasurable.integral_kernel (κ := K)).measurable,
    fun x => ⟨integral_nonneg fun y => (hf.bound y).1,?_⟩⟩
  change (∫ y, f y ∂K x) ≤ 1
  exact (integral_mono hf.integrable (integrable_const (1:ℝ))
    (fun y => (hf.bound y).2)).trans_eq (by simp)

omit [MeasurableSingletonClass κ] [IsProbabilityMeasure P] in
theorem observed_mass_of_test {f : V → ℝ} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (he : ∀ᵐ w ∂P, z (t,w) = f (GridKernel.label G t (H.label (w,t))))
    (k : Node N) (i : ι) :
    observedMass H z i t k = (G.block t).n t k i * f (GridKernel.label G t i) := by
  rw [observedMass,← H.atom _ ht k i]
  calc
    _ = ∫ _ in atomSet H t k i, f (GridKernel.label G t i) ∂P := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae he,ae_restrict_mem (atomSet_meas H t k i)] with w hw hx
      exact hw.trans (congrArg (fun j => f (GridKernel.label G t j)) hx.2)
    _ = _ := by rw [setIntegral_const,smul_eq_mul]; rfl

theorem kernel_slices {f : V → ℝ}
    (he : ∀ᵐ w ∂P.prod dt₁,
      z w.swap = f (GridKernel.label G w.2 (H.label w))) :
    SliceRows H z (kernelTest (GridKernel.row G) f)
      (kernelTest (biasKernel (GridKernel.row G)) f) := by
  filter_upwards [slices he,ae_restrict_mem measurableSet_Ioc] with t hs ht
  have hb := Ioc_subset_Icc_self ht
  have hm := observed_mass_of_test H (f := f) hb hs
  have hq : (G.block t).q = R.q := G.price _
  intro k y hy
  have hk : (t,y) ∈ GridKernel.gridSet k := ⟨hb,hy⟩
  rw [GridKernel.row_test G hk,GridKernel.row_bias_test G hk]
  simp only [ordinary,total,biased,Split.weight,hq,hm,and_self]

theorem kernel_charges {f : V → ℝ} (hf : UnitRow f)
    {Vj : ℝ × Ω → V} (hm : Measurable Vj)
    (he : ∀ᵐ w ∂P.prod dt₁, (Vj w.swap).val = v w) :
    Charged P 1 R.L (H.node ∘ Prod.swap) (H.A ∘ Prod.swap) (f ∘ Vj)
      (kernelTest (GridKernel.row G) f) ∧
    Charged P 1 R.L (H.node ∘ Prod.swap) (d ∘ Prod.swap) (f ∘ Vj)
      (kernelTest (biasKernel (GridKernel.row G)) f) := by
  apply charged_of_observed H (hf.comp hm)
  apply kernel_slices
  filter_upwards [he,H.step] with w hw hs
  exact congrArg f (Subtype.ext (hw.trans hs))

end LSV.ProductMeasure.Spread
