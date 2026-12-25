module

public import Lane_Flux.NodeLimit
public import Lane_Flux.Dual
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

/-!
# §5. The reference input and its weighted projections

Keep `WeakFP` and `reference_energy` unchanged. The time-space occupation
is the measure/kernel composition-product dt ⊗ₘ q, and every spatial
measure in the argument is formed directly from q and the given Borel w.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace LSV.BernsteinGrid

variable {T : ℝ} {q : ℝ → ProbabilityMeasure ℝ} {w : ST → ℝ}

def refKernel (q : ℝ → ProbabilityMeasure ℝ) (hq : Measurable q) : Kernel ℝ ℝ :=
  ⟨fun t ↦ (q t : Measure ℝ), measurable_subtype_coe.comp hq⟩

instance refKernel_markov (q : ℝ → ProbabilityMeasure ℝ) (hq : Measurable q) :
    IsMarkovKernel (refKernel q hq) :=
  ⟨fun t ↦ (inferInstance : IsProbabilityMeasure (q t : Measure ℝ))⟩

abbrev occ (T : ℝ) (q : ℝ → ProbabilityMeasure ℝ) (hq : Measurable q) : Measure ST :=
  (timeVol T) ⊗ₘ (refKernel q hq)

def spatialL (q : ℝ → ProbabilityMeasure ℝ) (w : ST → ℝ) (t : ℝ) :=
  weighted (q t : Measure ℝ) (fun u ↦ w (t,u))

lemma slice_meas (hw : Measurable w) (t : ℝ) :
    Measurable fun u ↦ w (t,u) :=
  hw.comp (measurable_const.prodMk measurable_id)

lemma occ_support (hq : Measurable q)
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ x ∂occ T q hq, x.2 ∈ Ioo (0:ℝ) 1 := by
  apply Measure.ae_compProd_of_ae_ae (measurable_snd measurableSet_Ioo)
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with t ht
  exact hs t (Ioc_subset_Icc_self ht)

lemma occ_slice {hq : Measurable q} (hi : Integrable w (occ T q hq)) :
    ∀ᵐ t ∂timeVol T, Integrable (fun u ↦ w (t,u)) (q t : Measure ℝ) :=
  ((Measure.integrable_compProd_iff hi.1).mp hi).1

lemma occ_aggregate {hq : Measurable q} (hm : Measurable w)
    (hi : Integrable w (occ T q hq)) :
    Integrable (fun t ↦ ∫ u, w (t,u) ∂(q t : Measure ℝ)) (timeVol T) := by
  apply ((Measure.integrable_compProd_iff hi.1).mp hi).2.mono'
    (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := refKernel q hq)).aestronglyMeasurable
  filter_upwards with t
  exact norm_integral_le_integral_norm _

lemma H_meas (hq : Measurable q) (hm : Measurable w) (hw : ∀ x, 0 ≤ w x)
    (N k : ℕ) : Measurable fun t ↦ H (spatialL q w t) N k := by
  have hf : Measurable (fun x : ST ↦ w x * bin N x.2 k) :=
    hm.mul ((bin_continuous N k).measurable.comp measurable_snd)
  have hg := hf.stronglyMeasurable.integral_kernel_prod_right' (κ := refKernel q hq)
  have he (t : ℝ) : H (spatialL q w t) N k =
      (k:ℝ) * ∫ u, w (t,u) * bin N u k ∂(q t : Measure ℝ) := by
    unfold H mass spatialL
    rw [weighted_integral (slice_meas hm t) (fun u ↦ hw (t,u))]
  simp_rw [he]
  exact measurable_const.mul hg.measurable

lemma rate_int {hq : Measurable q}
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w (occ T q hq)) :
    IntegrableOn (totalRate (spatialL q w)) (Ioc 0 T) := by
  have hi' : Integrable (fun x ↦ w x * x.2) (occ T q hq) := by
    refine hi.mul_bdd (c := (1:ℝ)) measurable_snd.aestronglyMeasurable ?_
    filter_upwards [occ_support hq hs] with x hx
    rw [Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2.le
  have he (t : ℝ) : totalRate (spatialL q w) t =
      ∫ u, w (t,u) * u ∂(q t : Measure ℝ) :=
    weighted_integral (slice_meas hm t) (fun u ↦ hw (t,u)) _
  rw [funext he]
  exact occ_aggregate (hm.mul measurable_snd) hi'

lemma spatialL_good {hq : Measurable q}
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w (occ T q hq)) :
    ∀ᵐ t ∂timeVol T, IsFiniteMeasure (spatialL q w t) ∧
      ∀ᵐ u ∂spatialL q w t, u ∈ Icc (0:ℝ) 1 := by
  filter_upwards [occ_slice hi, ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht ht'
  refine ⟨weighted_finite ht (fun u ↦ hw (t,u)), weighted_support (slice_meas hm t) ?_⟩
  exact (hs t (Ioc_subset_Icc_self ht')).mono (fun _ hu ↦ Ioo_subset_Icc_self hu)

theorem reference_weighted_energy {hq : Measurable q} (hT : 0 ≤ T)
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w (occ T q hq))
    (hfp : WeakFP T q (spatialL q w)) {N : ℕ} (hN : 2 ≤ N) :
    IntegrableOn (energyG (nodes q N) (fun t ↦ F (spatialL q w t) N) N) (Ioc 0 T) ∧
    (∫ t in Ioc 0 T, energyG (nodes q N) (fun t ↦ F (spatialL q w t) N) N t) ≤
      3/2 + ∫ t in Ioc 0 T, totalRate (spatialL q w) t :=
  reference_energy hfp hT
    (fun t ht ↦ (hs t ht).mono fun _ hu ↦ Ioo_subset_Icc_self hu)
    (spatialL_good hs hm hw hi) (rate_int hs hm hw hi) hN
    (fun k _ ↦ (H_meas hq hm hw N k).aestronglyMeasurable)

end LSV.BernsteinGrid
