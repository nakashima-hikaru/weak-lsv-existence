module

public import Lane_Flux.ProjectedMoment
public import Lane_Flux.LambdaMass

@[expose] public section

/-!
# §8. A deterministic Borel drift, with exact total mass

Only the positive finite conditional first moments on active rows are
used here. Neither conditional mean is assumed finite on inactive rows.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal Classical
namespace LSV.BernsteinGrid

variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
  {γ : ℝ → ℝ} {S : Basis} {Y : Proc S (Vec d)} {U : Proc S ℝ}
open LSV.Young LSV.GridKernel LSV.Coordinates LSV.Identification

variable {K : Rows d} {R : Kernel ST V}

def terminalRate (M : Market D) (γ : ℝ → ℝ) (R : Kernel ST V) (p : ℝ × ℝ × Vec d) :=
  marketAlpha D (p.1,p.2.1) * factorWeight M γ (p.1,p.2.2) /
    meanVersion (marketAlpha D) R (p.1,p.2.1)

lemma terminalRate_meas (M : Market D) (hγ : Measurable γ) (R : Kernel ST V) :
    Measurable (terminalRate M γ R) :=
  (((marketAlpha_meas D).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
    ((factorWeight_meas M hγ).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).div
    ((meanVersion_measurable (marketAlpha_meas D) R).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

lemma terminalRate_nonneg (M : Market D) (γ : ℝ → ℝ) (R : Kernel ST V) (p : ℝ × ℝ × Vec d) :
    0 ≤ terminalRate M γ R p :=
  div_nonneg (mul_nonneg (marketAlpha_nn D _) (factorWeight_pos M γ _).le)
    (meanVersion_pos _ _ _).le

lemma terminalRate_tag (M : Market D) (γ : ℝ → ℝ) (R : Kernel ST V)
    (U : Proc S ℝ) (Y : Proc S (Vec d)) :
    Function.uncurry (rate (terminalRate M γ R) U Y) =
      rowRate (marketAlpha D) R ∘ observedTag M γ U Y := by
  funext p
  simp only [Function.uncurry,rate,terminalRate,Function.comp_apply,rowRate,observedTag,
    positive_value (factorWeight_pos M γ _)]

lemma label_rate_section {z : ST} (D : Data d r) (R : Kernel ST V)
    (hz : 0 < marketAlpha D z → 0 < firstMoment R z ∧ firstMoment R z < ∞) :
    (∫⁻ v, ENNReal.ofReal (rowRate (marketAlpha D) R (z,v)) ∂R z) =
      ENNReal.ofReal (marketAlpha D z) := by
  have h := rowRate_section (PiLim := biasKernel R) (marketAlpha_nn D z)
    (fun ha ↦ ⟨hz ha,fun _ hs ↦ biasKernel_on (hz ha) hs⟩) MeasurableSet.univ
  rwa [Measure.restrict_univ,measure_univ,mul_one] at h

theorem terminalRate_mass [IsMarkovKernel R] (hγ : Measurable γ)
    (hu : Paths S D.T U (phi D.x₀)) (hy : Paths S D.T Y D.y₀)
    (hl : LabelLaw M γ U Y R) (hm : ActiveLabel M R) :
    let g := Function.uncurry (rate (terminalRate M γ R) U Y)
    Integrable g ((dt D.T).prod S.P) ∧
      (∫ p, g p ∂(dt D.T).prod S.P) = ∫ z, marketAlpha D z ∂marketOcc M := by
  let g := Function.uncurry (rate (terminalRate M γ R) U Y)
  have htag := observedTag_meas M hγ hu hy
  have hrow := rowRate_measurable (marketAlpha_meas D) R
  have hg : Measurable g := by
    unfold g
    rw [terminalRate_tag]
    exact hrow.comp htag
  have hn : 0 ≤ᵐ[(dt D.T).prod S.P] g :=
    ae_of_all _ fun _ ↦ terminalRate_nonneg _ _ _ _
  have he : (∫⁻ p, ENNReal.ofReal (g p) ∂(dt D.T).prod S.P) =
      ENNReal.ofReal (∫ z, marketAlpha D z ∂marketOcc M) := by
    have he' : (∫⁻ p, ENNReal.ofReal (rowRate (marketAlpha D) R p) ∂marketOcc M ⊗ₘ R) =
        ∫⁻ z, ENNReal.ofReal (marketAlpha D z) ∂marketOcc M := by
      rw [Measure.lintegral_compProd hrow.ennreal_ofReal]
      exact lintegral_congr_ae (hm.mono fun z hz ↦ label_rate_section D R hz)
    unfold LabelLaw at hl
    rw [← hl,lintegral_map hrow.ennreal_ofReal htag,
      ← ofReal_integral_eq_lintegral_ofReal (marketAlpha_int M)
        (ae_of_all _ (marketAlpha_nn D))] at he'
    unfold g
    rw [terminalRate_tag]
    exact he'
  have hi : Integrable g ((dt D.T).prod S.P) :=
    ⟨hg.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr
      (he.le.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at he
  exact ⟨hi,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hn)
    (integral_nonneg (marketAlpha_nn D))).mp he⟩

end LSV.BernsteinGrid
