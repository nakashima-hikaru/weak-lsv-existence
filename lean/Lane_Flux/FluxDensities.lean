module

public import Lane_Flux.FluxDensity

@[expose] public section

/-!
# §5, equation fluxdensities

The Q, H and F density *functions* are distinguished from their measures.
The reference law is not assumed to have a density: Q is its absolutely
continuous part. The singular part is killed by w.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace LSV.BernsteinGrid

variable {π μ : Measure ST} {w : ST → ℝ}

def productDensity (π μ : Measure ST) (w : ST → ℝ) (z : ST) :=
  rootDensity π μ z * gridDensity π μ w fCoeff z

lemma productDensity_meas (π μ : Measure ST) (hm : Measurable w) :
    Measurable (productDensity π μ w) :=
  (rootDensity_meas π μ).mul (gridDensity_meas π μ hm fCoeff)

lemma productDensity_nn (π μ : Measure ST) (hw : ∀ x, 0 ≤ w x) (z : ST) :
    0 ≤ productDensity π μ w z :=
  mul_nonneg (density_nonneg _ _ _) (gridDensity_nn _ _ hw fCoeff_nonneg _)

lemma density_positive_iff [IsFiniteMeasure π]
    (hs : ∀ᵐ z ∂π, z.2 ∈ Ioo (0:ℝ) 1) (μ : Measure ST)
    (w : ST → ℝ) :
    ∀ᵐ z ∂μ, 0 < productDensity π μ w z ↔ 0 < gridDensity π μ w hCoeff z := by
  filter_upwards [density_support μ hs, density_formula hs μ w] with z hz he
  rcases (density_nonneg π μ z).eq_or_lt with h|h
  · simp [productDensity,gridDensity,← h]
  have hu := hz h
  rw [productDensity,he.2]
  have hp : (0:ℝ) < 1/2 * (1-z.2) := mul_pos (by norm_num) (sub_pos.mpr hu.2)
  constructor
  · intro hx
    by_contra! hn
    exact hx.not_ge (mul_nonpos_of_nonneg_of_nonpos h.le (mul_nonpos_of_nonneg_of_nonpos hp.le hn))
  · exact fun hu' ↦ mul_pos h (mul_pos hp hu')

structure FluxDensities (π μ : Measure ST) (w : ST → ℝ) (K : ℝ) : Prop where
  split : weighted μ (rootDensity π μ) + π.singularPart μ = π
  singular : weighted (π.singularPart μ) w = 0
  alpha_singular : weighted (π.singularPart μ) (gridRate w hCoeff) = 0
  law : weighted μ (fun z ↦ w z * rootDensity π μ z) = weighted π w
  lambda : weighted μ (gridDensity π μ w hCoeff) = weighted π (gridRate w hCoeff)
  flux : weighted μ (gridDensity π μ w fCoeff) = weighted π (gridRate w fCoeff)
  formula : ∀ᵐ z ∂μ, gridDensity π μ w hCoeff z = z.2 * w z * rootDensity π μ z ∧
      gridDensity π μ w fCoeff z = (1/2:ℝ) * (1-z.2) * gridDensity π μ w hCoeff z
  product : ∀ᵐ z ∂μ, productDensity π μ w z = rootDensity (rootFlux π w) μ z ^ 2
  integrable : Integrable (productDensity π μ w) μ
  bound : (∫ z, productDensity π μ w z ∂μ) ≤ K
  ac_left : weighted μ (productDensity π μ w) ≪ weighted π (gridRate w hCoeff)
  ac_right : weighted π (gridRate w hCoeff) ≪ weighted μ (productDensity π μ w)

theorem fluxdensities_of_root [IsFiniteMeasure π] [IsFiniteMeasure μ]
    (hs : ∀ᵐ z ∂π, z.2 ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w π)
    (hac : rootFlux π w ≪ μ) (hsq : MemLp (rootDensity (rootFlux π w) μ) 2 μ)
    {K : ℝ} (hk : (∫ z, rootDensity (rootFlux π w) μ z ^ 2 ∂μ) ≤ K) :
    FluxDensities π μ w K := by
  have h := abs_w_of_flux hs hm hac
  have hH := gridDensity_measure hm hw hi h hCoeff_nonneg
  have hB : productDensity π μ w =ᵐ[μ] (fun z ↦ rootDensity (rootFlux π w) μ z ^ 2) :=
    density_QF_root (π := π) (μ := μ) hm hw
  have hp := density_positive_iff hs μ w
  refine ⟨density_decomposition _ _,weighted_singular_zero h,?_,
    density_weighted_eq hm (ae_of_all _ hw) (weighted_finite hi hw) h,
    hH,gridDensity_measure hm hw hi h fCoeff_nonneg,density_formula hs μ w,hB,
    hsq.integrable_sq.congr hB.symm,?_,?_,?_⟩
  · apply weighted_singular_zero
    rw [← hH]
    exact weighted_ac _ _
  · exact (integral_congr_ae hB).le.trans hk
  · rw [← hH]
    exact weighted_ac_of_pos (productDensity_meas _ _ hm) (gridDensity_meas _ _ hm hCoeff)
      (hp.mono fun _ hx ↦ hx.mp)
  · rw [← hH]
    exact weighted_ac_of_pos (gridDensity_meas _ _ hm hCoeff) (productDensity_meas _ _ hm)
      (hp.mono fun _ hx ↦ hx.mpr)

variable {T : ℝ} {q : ℝ → ProbabilityMeasure ℝ}

theorem fluxdensities {hq : Measurable q} (hT : 0 ≤ T)
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w (occ T q hq))
    (hfp : WeakFP T q (spatialL q w)) :
    FluxDensities (occ T q hq) (spreadRect T) w (energyCap T q w) := by
  obtain ⟨he,hb,hK,_⟩ := fluxRoot_cells hT hs hm hw hi hfp
  apply fluxdensities_of_root (occ_support hq hs) hm hw hi _ hb hK
  rw [← he]
  exact weighted_ac _ _

end LSV.BernsteinGrid
