module

public import Lane_Flux.LambdaPush
public import Lane_Flux.FactorWeight
public import Lane_Flux.ScaleOccupation
public import Lane_Rigidity.TerminalRow
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

@[expose] public section

/-!
# §8. Conditional first moments under the nonlinear chart

The projected label row and the unprojected factor row are allowed to
be different choices of conditional laws. We compare their extended
first moments by testing the actual joint measures on every Borel set.
There is no assumption of a globally finite γG first moment.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal Classical
namespace LSV.BernsteinGrid

variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
  {γ : ℝ → ℝ} {S : Basis} {Y : Proc S (Vec d)} {U : Proc S ℝ}
open LSV.Young LSV.GridKernel

lemma joint_section_lintegral {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    (μ : Measure X) [SFinite μ] (K : Kernel X E) [IsMarkovKernel K]
    {g : X × E → ℝ≥0∞} (hg : Measurable g) {A : Set X} (hA : MeasurableSet A) :
    (∫⁻ x in A, ∫⁻ y, g (x,y) ∂K x ∂μ) =
      ∫⁻ p, (Prod.fst ⁻¹' A).indicator g p ∂μ ⊗ₘ K := by
  rw [← lintegral_indicator hA,Measure.lintegral_compProd (hg.indicator (measurable_fst hA))]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ A <;> simp [Set.indicator,hx]

def weightLevel (M : Market D) (γ : ℝ → ℝ) (p : ST × Vec d) :=
  factorWeight M γ (p.1.1,p.2)

lemma weightLevel_meas (M : Market D) (hγ : Measurable γ) :
    Measurable (weightLevel M γ) :=
  (factorWeight_meas M hγ).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

def labelProjection (M : Market D) (γ : ℝ → ℝ) (p : ST × Vec d) : ST × V :=
  (priceChart p.1,positive (weightLevel M γ p))

lemma labelProjection_meas (M : Market D) (hγ : Measurable γ) :
    Measurable (labelProjection M γ) :=
  (priceChart_meas.comp measurable_fst).prodMk (positive_meas.comp (weightLevel_meas M hγ))

def weightMean (M : Market D) (γ : ℝ → ℝ) (K : Rows d) (z : ST) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (weightLevel M γ (z,y)) ∂K z

lemma weightMean_meas (M : Market D) (hγ : Measurable γ)
    (K : Rows d) [IsMarkovKernel K] : Measurable (weightMean M γ K) :=
  (weightLevel_meas M hγ).ennreal_ofReal.lintegral_kernel_prod_right' (κ := K)

theorem conditional_moment_chart {K : Rows d} [IsMarkovKernel K]
    {R : Kernel ST V} [IsMarkovKernel R] (hγ : Measurable γ)
    (h : (M.occupationMeasure ⊗ₘ K).map (labelProjection M γ) = marketOcc M ⊗ₘ R) :
    (firstMoment R ∘ priceChart) =ᵐ[M.occupationMeasure] weightMean M γ K := by
  let := finite_marketOcc M
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    ((firstMoment_measurable R).comp priceChart_meas) (weightMean_meas M hγ K)
  intro A hA _
  have hf : Measurable (fun p : ST × V ↦ ENNReal.ofReal p.2.val) :=
    (measurable_subtype_coe.comp measurable_snd).ennreal_ofReal
  have hB := priceBack_meas hA
  have hi : (∫⁻ z in A, (firstMoment R ∘ priceChart) z ∂M.occupationMeasure) =
      ∫⁻ z in priceBack ⁻¹' A, firstMoment R z ∂marketOcc M := by
    rw [← lintegral_indicator hA,← lintegral_indicator hB,← marketChart_map M,
      lintegral_map ((firstMoment_measurable R).indicator hB) priceChart_meas]
    apply lintegral_congr
    intro z
    simp only [Set.indicator,mem_preimage,priceBack_chart,Function.comp_apply]
  rw [hi]
  unfold firstMoment weightMean
  rw [joint_section_lintegral (marketOcc M) R hf hB,
    joint_section_lintegral M.occupationMeasure K (weightLevel_meas M hγ).ennreal_ofReal hA,
    ← h,lintegral_map (hf.indicator (measurable_fst hB)) (labelProjection_meas M hγ)]
  apply lintegral_congr
  intro p
  have hp : 0 < weightLevel M γ p := factorWeight_pos _ _ _
  simp only [Set.indicator,mem_preimage,labelProjection,priceBack_chart,positive_value hp]

end LSV.BernsteinGrid
