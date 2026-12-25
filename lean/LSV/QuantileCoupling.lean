module

public import LSV.QuantileCost

@[expose] public section

/-!
# §6. Single-segment quantile coupling

The prescribed terminal law is not assumed atomless. The input increment
is standardized; scaling of the two quantiles is proved pointwise. This
module proves the marginal and mean square identities for a fixed row.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
namespace LSV.TerminalLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → ℝ} {σ : ℝ} {μ ν : ProbabilityMeasure ℝ}

def rank (x : ℝ) : ℝ := cdf (normal : Measure ℝ) x

lemma rank_uniform : MeasurePreserving rank (normal : Measure ℝ)
    (volume.restrict (Ioo 0 1)) := by
  let := normal_null
  refine ⟨(cdf (normal : Measure ℝ)).mono.measurable, ?_⟩
  rw [restrict_Ioo_eq_restrict_Icc]
  exact Measure.cdf_map_eq_volume_restrict _

/-- Unscaled terminal quantile applied to the rank of the standardized
base increment. The variable σ in this construction is √Δ. -/
def xi (ν : ProbabilityMeasure ℝ) (σ : ℝ) (x : ℝ) : ℝ :=
  (ν : Measure ℝ).quantile (rank (x / σ))

lemma xi_measurable (ν : ProbabilityMeasure ℝ) (σ : ℝ) :
    Measurable (xi ν σ) :=
  (Measure.measurable_quantile _).comp
    (rank_uniform.measurable.comp (measurable_id'.div_const _))

lemma xi_law (ν : ProbabilityMeasure ℝ)
    (hD : MeasurePreserving (fun ω ↦ D ω / σ) P (normal : Measure ℝ)) :
    MeasurePreserving (fun ω ↦ xi ν σ (D ω)) P (ν : Measure ℝ) :=
  (Measure.measurePreserving_quantile _).comp (rank_uniform.comp hD)

lemma rescale_rank (hσ : 0 < σ)
    (hm : MeasurePreserving (fun x ↦ x / σ) (ν : Measure ℝ) (μ : Measure ℝ))
    (x : ℝ) :
    cdf (μ : Measure ℝ) x = cdf (ν : Measure ℝ) (x * σ) := by
  rw [cdf_eq_real, cdf_eq_real, Measure.real_def, Measure.real_def,
    ← hm.measure_preimage measurableSet_Iic.nullMeasurableSet]
  have e : (fun z ↦ z / σ) ⁻¹' Iic x = Iic (x * σ) := by
    ext z
    exact div_le_iff₀ hσ
  rw [e]

lemma rescale_quantile (hσ : 0 < σ)
    (hm : MeasurePreserving (fun x ↦ x / σ) (ν : Measure ℝ) (μ : Measure ℝ))
    {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    (ν : Measure ℝ).quantile u = (μ : Measure ℝ).quantile u * σ := by
  have hh (x : ℝ) : (μ : Measure ℝ).quantile u ≤ x ↔ (ν : Measure ℝ).quantile u / σ ≤ x := by
    rw [div_le_iff₀ hσ, Measure.quantile_le_iff _ hu.1 hu.2,
      Measure.quantile_le_iff _ hu.1 hu.2, rescale_rank hσ hm]
  exact (div_eq_iff hσ.ne').1 (le_antisymm ((hh _).1 le_rfl) ((hh _).2 le_rfl))

lemma second_memLp (h : unitSecond μ) :
    MemLp (fun x : ℝ ↦ x) 2 (μ : Measure ℝ) := by
  apply (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).2
  by_contra hf
  exact one_ne_zero (h.symm.trans (integral_undef hf))

lemma unscale_memLp (hσ : 0 < σ)
    (hD : MeasurePreserving (fun ω ↦ D ω / σ) P (μ : Measure ℝ))
    (h2 : unitSecond μ) : MemLp D 2 P := by
  have h := ((second_memLp h2).comp_measurePreserving hD).const_mul σ
  exact h.ae_eq (Eventually.of_forall (fun ω ↦ mul_div_cancel₀ (D ω) hσ.ne'))

theorem coupling_integrable (hσ : 0 < σ)
    (hD : MeasurePreserving (fun ω ↦ D ω / σ) P (normal : Measure ℝ))
    (hm : MeasurePreserving (fun x ↦ x / σ) (ν : Measure ℝ) (μ : Measure ℝ))
    (h2 : unitSecond μ) :
    Integrable (fun ω ↦ (D ω - xi ν σ (D ω))^2) P := by
  have h := (unscale_memLp hσ hD unit_normal).sub
    (unscale_memLp (D := fun ω ↦ xi ν σ (D ω)) hσ (hm.comp (xi_law ν hD)) h2)
  exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).1 h

theorem coupling_cost (hσ : 0 < σ)
    (hD : MeasurePreserving (fun ω ↦ D ω / σ) P (normal : Measure ℝ))
    (hm : MeasurePreserving (fun x ↦ x / σ) (ν : Measure ℝ) (μ : Measure ℝ)) :
    (∫ ω, (D ω - xi ν σ (D ω))^2 ∂P) = σ^2 * cost μ := by
  have hr := rank_uniform.comp hD
  let f := fun u ↦ ((μ : Measure ℝ).quantile u - (normal : Measure ℝ).quantile u)^2
  have hf : Measurable f :=
    ((Measure.measurable_quantile _).sub (Measure.measurable_quantile _)).pow_const _
  have H := integral_map hr.aemeasurable hf.aestronglyMeasurable
  rw [hr.map_eq] at H
  change _ = σ^2 * ∫ t in Ioo (0:ℝ) 1, f t
  rw [H, ← integral_const_mul]
  apply integral_congr_ae
  have hu := hr.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioo)
  have hz := hD.quasiMeasurePreserving.ae (Measure.quantile_cdf_ae (normal : Measure ℝ))
  filter_upwards [hu, hz] with ω huω hω
  let t := rank (D ω / σ)
  change (normal : Measure ℝ).quantile t = D ω / σ at hω
  change (D ω - (ν : Measure ℝ).quantile t)^2 =
    σ^2 * ((μ : Measure ℝ).quantile t - (normal : Measure ℝ).quantile t)^2
  rw [rescale_quantile hσ hm (show t ∈ Ioo (0:ℝ) 1 from huω), hω]
  field_simp
  ring

theorem coupling_bound {ε Δ : ℝ} (hΔ : 0 < Δ)
    (hD : MeasurePreserving (fun ω ↦ D ω / √Δ) P (normal : Measure ℝ))
    (hm : MeasurePreserving (fun x ↦ x / √Δ) (ν : Measure ℝ) (μ : Measure ℝ))
    (hc : cost μ ≤ ε) :
    (∫ ω, (D ω - xi ν (√Δ) (D ω))^2 ∂P) ≤ Δ * ε := by
  rw [coupling_cost (Real.sqrt_pos.2 hΔ) hD hm, Real.sq_sqrt hΔ.le]
  exact mul_le_mul_of_nonneg_left hc hΔ.le

end LSV.TerminalLaw
