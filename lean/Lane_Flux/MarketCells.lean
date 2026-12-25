module

public import Lane_Flux.LambdaMass

@[expose] public section

/-!
# §2 → §5. End-to-end reference input for any prescribed market

The start, mesh equations, positivity, cell energy, root-flux identification
and three strong cell limits below all use only the input Market D.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement LSV.Coordinates
open scoped ENNReal NNReal
namespace LSV.BernsteinGrid

variable {d r : ℕ} {D : Data d r}

theorem marketGrid_initial (M : Market D) (N k : ℕ) :
    mass (marketQ M 0) N k = bin N (phi D.x₀) k :=
  marketQ_zero M (bin_continuous N k).measurable

theorem marketGrid_ref (M : Market D) {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N) :
    AbsolutelyContinuousOnInterval (fun t ↦ mass (marketQ M t) N k) 0 D.T ∧
    ∀ᵐ t ∂timeVol D.T, HasDerivAt (fun s ↦ mass (marketQ M s) N k)
      (J (marketL M t) N (k+1) - J (marketL M t) N k) t :=
  gridref (referenceFP M) (marketL_good M) hN hk

theorem marketGrid_positive (M : Market D) (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ k ≤ N, ∀ t ∈ Icc 0 D.T, c ≤ mass (marketQ M t) N k :=
  gridpositive (referenceFP M) D.hT.le (marketQ_supported M) N

theorem marketGrid_energy (M : Market D) {N : ℕ} (hN : 2 ≤ N) :
    Integrable (fun z ↦ qGrid N (marketQ M) z * fGrid N (marketL M) z) (spreadRect D.T) ∧
    (∫ z, qGrid N (marketQ M) z * fGrid N (marketL M) z ∂spreadRect D.T) ≤ 5/2 := by
  obtain ⟨hi,hb⟩ := gridEnergyBound_cells D.hT.le (marketQ_supported M) (marketWgt_meas D)
    (marketWgt_nn D) (wint M).1 (referenceFP M) hN
  exact ⟨hi,hb.trans (marketEnergyCap_le M)⟩

theorem marketGrid_root (M : Market D) :
    let b := cellRoot (marketOcc M) (marketWgt D) D.T
    weighted (spreadRect D.T) b = rootFlux (marketOcc M) (marketWgt D) ∧
    MemLp b 2 (spreadRect D.T) ∧ (∫ z, b z ^ 2 ∂spreadRect D.T) ≤ 5/2 ∧
    ∀ f : ST → ℝ, MemLp f 2 (spreadRect D.T) →
      Tendsto (fun N ↦ ∫ z, rootGrid N (marketQ M) (marketWgt D) z * f z ∂spreadRect D.T)
        atTop (𝓝 (∫ z, b z * f z ∂spreadRect D.T)) := by
  obtain ⟨he,hi,hb,ht⟩ := fluxRoot_cells D.hT.le (marketQ_supported M) (marketWgt_meas D)
    (marketWgt_nn D) (wint M).1 (referenceFP M)
  exact ⟨he,hi,hb.trans (marketEnergyCap_le M),ht⟩

theorem marketGrid_densities (M : Market D) :
    FluxDensities (marketOcc M) (spreadRect D.T) (marketWgt D) (5/2) := by
  have h := fluxdensities D.hT.le (marketQ_supported M) (marketWgt_meas D)
    (marketWgt_nn D) (wint M).1 (referenceFP M)
  exact { h with bound := h.bound.trans (marketEnergyCap_le M) }

lemma gridRate_alpha (D : Data d r) :
    gridRate (marketWgt D) hCoeff = marketAlpha D := by
  funext z
  by_cases hz : z.2 ∈ Ioo (0:ℝ) 1
  · rw [gridRate,marketAlpha,hCoeff_unit (Ioo_subset_Icc_self hz)]
  · simp [gridRate,marketAlpha,marketWgt,hz]

lemma gridRate_flux (D : Data d r) :
    gridRate (marketWgt D) fCoeff = (fun z ↦ 1/2 * (1-z.2) * marketAlpha D z) := by
  funext z
  by_cases hz : z.2 ∈ Ioo (0:ℝ) 1
  · rw [gridRate,marketAlpha,fCoeff_unit (Ioo_subset_Icc_self hz),mul_assoc]
  · simp [gridRate,marketAlpha,marketWgt,hz]

theorem marketGrid_fluxes (M : Market D) :
    let π := marketOcc M
    let μ := spreadRect D.T
    let w := marketWgt D
    weighted μ (gridDensity π μ w hCoeff) = weighted π (marketAlpha D) ∧
    weighted μ (gridDensity π μ w fCoeff) =
      weighted π (fun z ↦ 1/2 * (1-z.2) * marketAlpha D z) ∧
    weighted (π.singularPart μ) (marketAlpha D) = 0 ∧
    weighted μ (productDensity π μ w) ≪ weighted π (marketAlpha D) ∧
    weighted π (marketAlpha D) ≪ weighted μ (productDensity π μ w) := by
  have h := marketGrid_densities M
  have h₁ := h.lambda
  have h₂ := h.flux
  have h₃ := h.alpha_singular
  have h₄ := h.ac_left
  have h₅ := h.ac_right
  rw [gridRate_alpha] at h₁ h₃ h₄ h₅
  rw [gridRate_flux] at h₂
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

theorem marketGrid_convergence (M : Market D) :
    let π := marketOcc M
    let μ := spreadRect D.T
    let L := marketL M
    let H₀ := gridDensity π μ (marketWgt D) hCoeff
    let F₀ := gridDensity π μ (marketWgt D) fCoeff
    let QF := productDensity π μ (marketWgt D)
    Tendsto (fun N ↦ ∫ z, |hGrid N L z - H₀ z| ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun N ↦ ∫ z, |fGrid N L z - F₀ z| ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun N ↦ ∫ z, |min (qGrid N (marketQ M) z * fGrid N L z) (QF z) - QF z| ∂μ)
      atTop (𝓝 0) :=
  gridconv D.hT.le (marketQ_supported M) (marketWgt_meas D)
    (marketWgt_nn D) (wint M).1 (referenceFP M)

end LSV.BernsteinGrid
