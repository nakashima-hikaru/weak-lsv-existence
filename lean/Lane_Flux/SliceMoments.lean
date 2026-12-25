module

public import Lane_Flux.FluxDensities
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

@[expose] public section

/-!
# §5. Recovering the slice moments from the time-space identities

Separate the two operations: (1) identify the time-space measure, (2)
compare its moments on every measurable time set to get a.e.-time equality
or domination. This avoids assuming slice-wise densities in advance.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace LSV.BernsteinGrid

lemma restrict_spread_rect (T : ℝ) :
    (spreadRect T).restrict (univ ×ˢ Icc (0:ℝ) 1) = rectVol T := by
  rw [spreadRect,← Measure.prod_restrict,Measure.restrict_univ,restrict_spread_unit]

lemma rectVol_le_spread (T : ℝ) : rectVol T ≤ spreadRect T := by
  rw [← restrict_spread_rect]
  exact Measure.restrict_le_self

lemma weighted_unit {T : ℝ} {g : ST → ℝ}
    (hs : ∀ᵐ z ∂weighted (spreadRect T) g, z.2 ∈ Icc (0:ℝ) 1) :
    weighted (rectVol T) g = weighted (spreadRect T) g := by
  rw [← restrict_spread_rect,weighted,← restrict_withDensity
    (MeasurableSet.univ.prod measurableSet_Icc)]
  exact Measure.restrict_eq_self_of_ae_mem (hs.mono fun _ h ↦ ⟨mem_univ _,h⟩)

lemma bin_times_int {μ : Measure ST} {g : ST → ℝ}
    (hs : ∀ᵐ z ∂μ, z.2 ∈ Icc (0:ℝ) 1) (hi : Integrable g μ) (N k : ℕ) :
    Integrable (fun z ↦ g z * bin N z.2 k) μ := by
  refine hi.mul_bdd (c := (1:ℝ))
    ((bin_continuous N k).comp continuous_snd).aestronglyMeasurable ?_
  filter_upwards [hs] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg (bin_nonneg hz.1 hz.2 N k)]
  exact bin_le_one hz.1 hz.2 N k

lemma weighted_test_time {μ : Measure ST} {s : Set ℝ} (hs : MeasurableSet s)
    {g : ST → ℝ} (hm : Measurable g) (hg : ∀ z, 0 ≤ g z) (N k : ℕ) :
    (∫ z in s ×ˢ (univ : Set ℝ), bin N z.2 k ∂weighted μ g) =
      ∫ z in s ×ˢ (univ : Set ℝ), g z * bin N z.2 k ∂μ := by
  rw [weighted, setIntegral_withDensity_eq_setIntegral_toReal_smul
    hm.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
    _ (hs.prod MeasurableSet.univ)]
  simp only [ENNReal.toReal_ofReal (hg _),smul_eq_mul]

variable {T : ℝ} {q : ℝ → ProbabilityMeasure ℝ} {w g : ST → ℝ}

def monoMoment (g : ST → ℝ) (N k : ℕ) (t : ℝ) :=
  binMoment N k (fun u ↦ g (t,u))

lemma monoMoment_int (hg : Integrable g (rectVol T)) (N k : ℕ) :
    Integrable (monoMoment g N k) (timeVol T) :=
  (bin_times_int (rectVol_support T) hg N k).integral_prod_left

lemma setIntegral_monoMoment {s : Set ℝ} (hs : MeasurableSet s)
    (hm : Measurable g) (hn : ∀ z, 0 ≤ g z) (hg : Integrable g (rectVol T))
    (N k : ℕ) :
    (∫ t in s, monoMoment g N k t ∂timeVol T) =
      ∫ z in s ×ˢ (univ : Set ℝ), bin N z.2 k ∂weighted (rectVol T) g := by
  rw [weighted_test_time hs hm hn, setIntegral_prod _
    (bin_times_int (rectVol_support T) hg N k).integrableOn]
  simp only [Measure.restrict_univ]
  rfl

lemma occ_binMoment_int {hq : Measurable q}
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ z, 0 ≤ w z) (hi : Integrable w (occ T q hq))
    (N k : ℕ) : Integrable (fun t ↦ mass (spatialL q w t) N k) (timeVol T) := by
  have hm' : Measurable (fun z : ST ↦ w z * bin N z.2 k) :=
    hm.mul ((bin_continuous N k).measurable.comp measurable_snd)
  have hi' := bin_times_int ((occ_support hq hs).mono
    fun _ h ↦ Ioo_subset_Icc_self h) hi N k
  exact (occ_aggregate hm' hi').congr (ae_of_all _ fun t ↦
    (weighted_integral (slice_meas hm t) (fun u ↦ hw (t,u)) _).symm)

lemma setIntegral_occ_binMoment {hq : Measurable q} {s : Set ℝ} (hS : MeasurableSet s)
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ z, 0 ≤ w z) (hi : Integrable w (occ T q hq))
    (N k : ℕ) :
    (∫ t in s, mass (spatialL q w t) N k ∂timeVol T) =
      ∫ z in s ×ˢ (univ : Set ℝ), bin N z.2 k ∂weighted (occ T q hq) w := by
  have hi' := bin_times_int ((occ_support hq hs).mono fun _ h ↦ Ioo_subset_Icc_self h) hi N k
  rw [weighted_test_time hS hm hw,Measure.setIntegral_compProd hS MeasurableSet.univ hi'.integrableOn]
  simp only [Measure.restrict_univ]
  exact integral_congr_ae (ae_of_all _ fun t ↦
    weighted_integral (μ := (q t : Measure ℝ)) (slice_meas hm t) (fun u ↦ hw (t,u))
      (fun u ↦ bin N u k))

theorem monoMoment_eq_of_measure {hq : Measurable q}
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ z, 0 ≤ w z) (hi : Integrable w (occ T q hq))
    (hgm : Measurable g) (hgn : ∀ z, 0 ≤ g z) (hg : Integrable g (rectVol T))
    (he : weighted (rectVol T) g = weighted (occ T q hq) w) (N : ℕ) :
    ∀ᵐ t ∂timeVol T, ∀ k, monoMoment g N k t = mass (spatialL q w t) N k := by
  apply ae_all_iff.mpr
  intro k
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (monoMoment_int hg N k) (occ_binMoment_int hs hm hw hi N k) ?_
  intro s hS _
  rw [setIntegral_monoMoment hS hgm hgn hg,
      setIntegral_occ_binMoment hS hs hm hw hi,he]

theorem monoMoment_le_of_measure {hq : Measurable q}
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hgm : Measurable g) (hgn : ∀ z, 0 ≤ g z) (hg : Integrable g (rectVol T))
    (he : weighted (rectVol T) g ≤ occ T q hq) (N : ℕ) :
    ∀ᵐ t ∂timeVol T, ∀ k, monoMoment g N k t ≤ mass (q t : Measure ℝ) N k := by
  have hu := (occ_support hq hs).mono (fun _ h ↦ Ioo_subset_Icc_self h)
  apply ae_all_iff.mpr
  intro k
  have hm : Measurable (fun z : ST ↦ bin N z.2 k) :=
    (bin_continuous N k).measurable.comp measurable_snd
  have hi : Integrable (fun z : ST ↦ bin N z.2 k) (occ T q hq) := by
    simpa only [one_mul] using bin_times_int hu (integrable_const (1:ℝ)) N k
  refine ae_le_of_forall_setIntegral_le (monoMoment_int hg N k) (occ_aggregate hm hi) ?_
  intro s hS _
  rw [setIntegral_monoMoment hS hgm hgn hg]
  have h := integral_mono_measure (Measure.restrict_mono
    (Subset.rfl : s ×ˢ (univ : Set ℝ) ⊆ _) he)
    (show 0 ≤ᵐ[(occ T q hq).restrict (s ×ˢ (univ : Set ℝ))]
      (fun z ↦ bin N z.2 k) from
        (ae_restrict_of_ae hu).mono fun z hz ↦ bin_nonneg hz.1 hz.2 N k)
    hi.integrableOn
  rw [Measure.setIntegral_compProd hS MeasurableSet.univ hi.integrableOn] at h
  simp only [Measure.restrict_univ] at h
  exact h

end LSV.BernsteinGrid
