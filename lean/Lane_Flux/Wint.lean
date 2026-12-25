module

public import Lane_Flux.MarketIto
public import Lane_Flux.LiftBudget

@[expose] public section

/-!
# §2, equation wint. Integrability from the given ScalarEquation

A nonnegative lower bound on the compensated square root and the stopped
martingale Fatou estimate give the cost in expectation. No integrability
assumption on c² under the market law is added.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement LSV.Coordinates
open LSV.Identification
open scoped ENNReal NNReal
namespace LSV.BernsteinGrid

variable {d r : ℕ} {D : Data d r}

abbrev marketClock (M : Market D) : Measure (ℝ × M.S.Ω) := (timeVol D.T).prod M.S.P

def marketMap (M : Market D) (z : ℝ × M.S.Ω) := (z.1,marketU M z.1 z.2)

lemma marketMap_meas (M : Market D) : Measurable (marketMap M) :=
  measurable_fst.prodMk (marketU_paths M).joint

lemma marketMap_preserves (M : Market D) :
    MeasurePreserving (marketMap M) (marketClock M) (marketOcc M) :=
  ⟨marketMap_meas M,(marketOcc_eq M).symm⟩

lemma refCost_meas (M : Market D) :
    Measurable (fun z : ℝ × M.S.Ω ↦ refCost M z.1 z.2) := by
  have h := (marketU_paths M).joint
  exact ((measurable_const.add (measurable_const.mul h)).div (measurable_const.mul h.sqrt)).mul
    ((marketWgt_meas D).comp (marketMap_meas M))

lemma refCost_bound (M : Market D) :
    Integrable (fun z : ℝ × M.S.Ω ↦ refCost M z.1 z.2) (marketClock M) ∧
      (∫ z, refCost M z.1 z.2 ∂marketClock M) ≤ √(phi D.x₀) := by
  have hm := refCost_meas M
  have hm' : Measurable (fun ω ↦ ∫ s, refCost M s ω ∂dt D.T) :=
    (hm.stronglyMeasurable.integral_prod_left' (μ := timeVol D.T)).measurable
  have hx : ∀ᵐ ω ∂M.S.P, √(marketU M 0 ω) = √(phi D.x₀) :=
    (marketU_paths M).starts.mono fun _ h ↦ congrArg Real.sqrt h
  have h := reference_sqrt_lift M
  obtain ⟨hi,hb⟩ := lift_cost D.hT.le h hx (Real.sqrt_nonneg _)
    (fun _ _ _ ↦ Real.sqrt_nonneg _) (refCost_nn M) hm'
  have hp := (h.toFinite D.hT.le M.noise).1
  have hI : Integrable (fun z : ℝ × M.S.Ω ↦ refCost M z.1 z.2) (marketClock M) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hp] with ω hω
      simpa only [Pi.neg_def,neg_neg,dt,timeVol] using hω.neg
    · refine hi.congr (ae_of_all _ fun ω ↦ integral_congr_ae ?_)
      filter_upwards with s
      exact (Real.norm_of_nonneg (refCost_nn M s ω)).symm
  rw [integral_prod_symm _ hI]
  exact ⟨hI,hb⟩

lemma marketClock_wint (M : Market D) :
    Integrable (marketWgt D ∘ marketMap M) (marketClock M) ∧
      (∫ z, marketWgt D (marketMap M z) ∂marketClock M) ≤ 8 * √(phi D.x₀) := by
  obtain ⟨hi,hb⟩ := refCost_bound M
  have hI := hi.const_mul (8:ℝ)
  have h : Integrable (marketWgt D ∘ marketMap M) (marketClock M) := by
    apply hI.mono' ((marketWgt_meas D).comp (marketMap_meas M)).aestronglyMeasurable
    filter_upwards with z
    rw [Function.comp_apply, Real.norm_of_nonneg (marketWgt_nn D _)]
    exact refCost_control M z.1 z.2
  refine ⟨h,?_⟩
  have he := integral_mono h hI (fun z ↦ refCost_control M z.1 z.2)
  rw [integral_const_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left hb (by norm_num))

theorem wint (M : Market D) : Integrable (marketWgt D) (marketOcc M) ∧
    (∫ z, marketWgt D z ∂marketOcc M) ≤ 8 * √(phi D.x₀) := by
  obtain ⟨hi,hb⟩ := marketClock_wint M
  refine ⟨((marketMap_preserves M).integrable_comp (marketWgt_meas D).aestronglyMeasurable).mp hi,?_⟩
  rw [← (marketMap_preserves M).map_eq,integral_map (marketMap_meas M).aemeasurable
    (marketWgt_meas D).aestronglyMeasurable]
  exact hb

end LSV.BernsteinGrid
