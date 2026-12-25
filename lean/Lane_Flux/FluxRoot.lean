module

public import Lane_Flux.Reference

@[expose] public section

/-!
# §5, fluxRoot. Identification of the square-integrable weighted flux

The binomial node argument uses one dual estimate before taking a limit,
avoiding subsequence selection. The source occupation can have a singular
part: the proof never divides by a density of the occupation.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace LSV.BernsteinGrid

def fluxWeight (w : ST → ℝ) (x : ST) : ℝ :=
  √(w x) * rootCoeff x.2

def rootFlux (π : Measure ST) (w : ST → ℝ) : Measure ST :=
  weighted π (fluxWeight w)

lemma fluxWeight_meas {w : ST → ℝ} (hm : Measurable w) : Measurable (fluxWeight w) :=
  hm.sqrt.mul (rootCoeff_continuous.measurable.comp measurable_snd)

lemma fluxWeight_nn (w : ST → ℝ) (x : ST) : 0 ≤ fluxWeight w x :=
  mul_nonneg (Real.sqrt_nonneg _) (rootCoeff_nonneg _)

lemma fluxWeight_eq {w : ST → ℝ} (hw : ∀ x, 0 ≤ w x) (x : ST) :
    fluxWeight w x = √(x.2 * (1-x.2) * w x / 2) := by
  unfold fluxWeight rootCoeff
  rw [show x.2 * (1-x.2) * w x / 2 = w x * (x.2 * (1-x.2) / 2) by ring,
    Real.sqrt_mul (hw x)]

lemma rootFlux_finite {π : Measure ST} [IsFiniteMeasure π] {w : ST → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hi : Integrable w π) :
    IsFiniteMeasure (rootFlux π w) := by
  refine weighted_finite ?_ (fluxWeight_nn w)
  apply (sqrt_integrable hi hw).mul_bdd (c := (1:ℝ))
    (rootCoeff_continuous.comp continuous_snd).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, Function.comp_apply, abs_of_nonneg (rootCoeff_nonneg _)]
  exact rootCoeff_le _

lemma rootFlux_test_limit {π : Measure ST} [IsFiniteMeasure π] {w : ST → ℝ}
    (hs : ∀ᵐ x ∂π, x.2 ∈ Icc (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w π) (f : ST →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ x, √(w x) * nodeTest N (f * coeffTest) x ∂π) atTop
      (𝓝 (∫ x, f x ∂rootFlux π w)) := by
  let _ := weighted_finite (sqrt_integrable hi hw) (fun _ ↦ Real.sqrt_nonneg _)
  have h := nodeTest_limit (weighted_support hm.sqrt hs) (f * coeffTest)
  simp_rw [weighted_integral hm.sqrt (fun _ ↦ Real.sqrt_nonneg _)] at h
  have he : (∫ x, √(w x) * (f * coeffTest) x ∂π) = ∫ x, f x ∂rootFlux π w := by
    unfold rootFlux
    rw [weighted_integral (fluxWeight_meas hm) (fluxWeight_nn w)]
    apply integral_congr_ae
    filter_upwards with x
    change √(w x) * (f x * rootCoeff x.2) = √(w x) * rootCoeff x.2 * f x
    ring
  rw [← he]
  exact h

lemma dual_slice {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ u ∂μ, u ∈ Ioo (0:ℝ) 1)
    {w : ℝ → ℝ} (hm : Measurable w) (hw : ∀ u, 0 ≤ w u) (hi : Integrable w μ)
    {N : ℕ} (hN : 0 < N) (f : ST →ᵇ ℝ) (t : ℝ) :
    2 * (∫ u, √(w u) * nodeTest N (f*coeffTest) (t,u) ∂μ) -
       (1+(N:ℝ)⁻¹) * (∫ u, nodeTest N (f*f) (t,u) ∂unitVol) ≤
        ∑ k ∈ Finset.range (N+1), mass μ N k * F (weighted μ w) N k := by
  have hcc := hs.mono (fun _ hx ↦ Ioo_subset_Icc_self hx)
  let _ := weighted_finite (sqrt_integrable hi hw) (fun _ ↦ Real.sqrt_nonneg _)
  rw [unit_node_identity hN, ← weighted_integral hm.sqrt (fun u ↦ Real.sqrt_nonneg (w u))
    (fun u ↦ nodeTest N (f * coeffTest) (t,u))]
  simp only [nodeTest]
  rw [integrated_basis (weighted_support hm.sqrt hcc), Finset.mul_sum,
      ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have h := node_dual hs hm hw hi hN (Nat.le_of_lt_succ (Finset.mem_range.1 hk)) (f (t,site N k))
  rw [pow_two] at h
  exact h

variable {T : ℝ} {q : ℝ → ProbabilityMeasure ℝ} {w : ST → ℝ}

abbrev energyCap (T : ℝ) (q : ℝ → ProbabilityMeasure ℝ) (w : ST → ℝ) :=
  3/2 + ∫ t in Ioc 0 T, totalRate (spatialL q w) t

lemma dual_grid {hq : Measurable q} (hT : 0 ≤ T)
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w (occ T q hq))
    (hfp : WeakFP T q (spatialL q w)) {N : ℕ} (hN : 2 ≤ N) (f : ST →ᵇ ℝ) :
    2 * (∫ x, √(w x) * nodeTest N (f * coeffTest) x ∂occ T q hq) -
     (1+(N:ℝ)⁻¹) * (∫ x, nodeTest N (f*f) x ∂rectVol T) ≤ energyCap T q w := by
  have hcc := (occ_support hq hs).mono (fun _ hu ↦ Ioo_subset_Icc_self hu)
  let G (x : ST) := √(w x) * nodeTest N (f * coeffTest) x
  have hg : Measurable G :=
    hm.sqrt.mul (nodeTest_continuous N (f * coeffTest).continuous).measurable
  have hgI : Integrable G (occ T q hq) :=
    (sqrt_integrable hi hw).mul_bdd
      (nodeTest_continuous N (f * coeffTest).continuous).aestronglyMeasurable
      (hcc.mono (fun _ hx ↦ nodeTest_bound N (f * coeffTest) hx))
  have hgA := occ_aggregate hg hgI
  have hfI : Integrable (nodeTest N (f*f)) (rectVol T) := nodeTest_int (rectVol_support T) N (f * f)
  obtain ⟨heI,he⟩ := reference_weighted_energy hT hs hm hw hi hfp hN
  rw [Measure.integral_compProd hgI, integral_prod _ hfI]
  change 2 * (∫ t, ∫ u, G (t,u) ∂(q t : Measure ℝ) ∂timeVol T) -
    (1+(N:ℝ)⁻¹) * (∫ t, ∫ u, nodeTest N (f*f) (t,u) ∂unitVol ∂timeVol T) ≤ _
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hgA.const_mul _) (hfI.integral_prod_left.const_mul _)]
  refine le_trans (integral_mono_ae
    ((hgA.const_mul (2:ℝ)).sub (hfI.integral_prod_left.const_mul (1+(N:ℝ)⁻¹))) heI ?_) he
  filter_upwards [occ_slice hi, ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht h
  exact dual_slice (hs t (Ioc_subset_Icc_self h)) (slice_meas hm t)
    (fun u ↦ hw (t,u)) ht (by omega : 0 < N) f t

theorem reference_dual {hq : Measurable q} (hT : 0 ≤ T)
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w (occ T q hq))
    (hfp : WeakFP T q (spatialL q w)) :
    DualEnergy (rectVol T) (rootFlux (occ T q hq) w) (energyCap T q w) := by
  intro f
  have hcc := (occ_support hq hs).mono (fun _ hu ↦ Ioo_subset_Icc_self hu)
  have hlim := ((rootFlux_test_limit hcc hm hw hi f).const_mul 2).sub
    (unit_node_limit T (f*f))
  simp only [pow_two]
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
  exact dual_grid hT hs hm hw hi hfp hN f

/-- The density of equation (fluxRoot), including its exact L² bound. -/
theorem fluxRoot {hq : Measurable q} (hT : 0 ≤ T)
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w (occ T q hq))
    (hfp : WeakFP T q (spatialL q w)) :
    ∃ b : ST → ℝ, Measurable b ∧ (∀ x, 0 ≤ b x) ∧
      MemLp b 2 (rectVol T) ∧ (∫ x, b x ^ 2 ∂rectVol T) ≤ energyCap T q w ∧
      (rectVol T).withDensity (fun x ↦ ENNReal.ofReal (b x)) =
        (occ T q hq).withDensity (fun x ↦ ENNReal.ofReal √(x.2 * (1-x.2) * w x / 2)) := by
  let _ := rootFlux_finite hw hi
  have hd := reference_dual hT hs hm hw hi hfp
  obtain ⟨h₂,hb⟩ := hd.square_integrable
  refine ⟨_, rootDensity_meas _ _, (fun _ ↦ ENNReal.toReal_nonneg), h₂, hb, ?_⟩
  rw [rootDensity_eq hd.absolutelyContinuous]
  unfold rootFlux weighted
  simp_rw [fluxWeight_eq hw]

end LSV.BernsteinGrid
