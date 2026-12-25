module

public import Lane_Flux.ChartMatch
public import Lane_Flux.UnitReference
public import Lane_Flux.MarketCells
public import Lane_Rigidity.ObservedPairLimits

@[expose] public section

/-!
# §8. Actual grid and reference measures in the chart-identification theorem
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal Classical
namespace LSV.BernsteinGrid

variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
  {γ : ℝ → ℝ} {S : Basis} {Y : Proc S (Vec d)} {U : Proc S ℝ}
open LSV.Young LSV.GridKernel LSV.Coordinates LSV.Identification
open LSV.RigidityGrid LSV.GridKernel LSV.RateControl LSV.GridStop LSV.RateApprox

variable {Z : Type*} [MeasurableSpace Z] {Q : Measure Z} {F : Steps Q} {b : S.Ω → Z}

abbrev gridView (U : Proc S ℝ) (w : S.Ω × ℝ) : ℝ := U w.2 w.1

def LabelReads (M : Market D) (γ : ℝ → ℝ) (Y : Proc S (Vec d)) (F : Steps Q)
    (b : S.Ω → Z) : Prop :=
  ∀ᵐ w ∂S.P.prod dt₁, F.v (b w.1) w.2 = factorWeight M γ (w.2,Y w.2 w.1)

lemma gridView_meas (hu : Paths S D.T U (phi D.x₀)) : Measurable (gridView U) :=
  hu.joint.comp measurable_swap

lemma unitReference_law (M : Market D) (hT : D.T = 1) :
    (unitReference M hT).law = marketOcc M := by
  change occ 1 (marketQ M) (marketQ_meas M) = _
  rw [← hT]

lemma unitReference_active (M : Market D) (hT : D.T = 1) :
    active (unitReference M hT) = marketAlpha D := gridRate_alpha D

lemma grid_time_swap (S : Basis) (hT : D.T = 1) :
    (S.P.prod dt₁).map Prod.swap = (dt D.T).prod S.P := by
  rw [Measure.prod_swap,dt,hT]

lemma marketQ_phi (M : Market D) (t : ℝ) :
    (marketQ M t : Measure ℝ) = (M.μ t).map phi := by
  rw [Market.μ,Measure.map_map phi_continuous.measurable
    (slice_joint (Y := M.X) M.equation.paths.joint t)]
  rfl

theorem gridView_law (hT : D.T = 1) (hu : Paths S D.T U (phi D.x₀))
    (hq : ∀ t ∈ Icc 0 D.T, S.P.map (U t) = (M.μ t).map phi) :
    (S.P.prod dt₁).map (fun w ↦ (w.2,gridView U w)) = (unitReference M hT).law := by
  have he : occupation S D.T U = occupation M.S D.T (marketU M) :=
    occupation_of_marginals (X := U) (X' := marketU M)
      hu.joint (marketU_paths M).joint (fun t ht ↦ (hq t ht).trans (marketQ_phi M t).symm)
  rw [unitReference_law,marketOcc_eq,← he,occupation,← grid_time_swap S hT,
    Measure.map_map (measurable_fst.prodMk hu.joint) measurable_swap]
  rfl

theorem gridView_labels (hT : D.T = 1) (hu : Paths S D.T U (phi D.x₀))
    (hy : Paths S D.T Y D.y₀)
    (hq : ∀ t ∈ Icc 0 D.T, S.P.map (U t) = (M.μ t).map phi)
    (hγ : Measurable γ) (hb : Measurable b) (hf : LabelReads M γ Y F b) :
    LabelLaw M γ U Y (limitRow F S.P b (gridView U)) := by
  unfold LabelLaw
  rw [← grid_time_swap S hT,Measure.map_map (observedTag_meas M hγ hu hy) measurable_swap,
    ← unitReference_law M hT,
    ← limitRow_joint F hb (gridView_meas hu) (gridView_law hT hu hq)]
  apply Measure.map_congr
  unfold LabelReads at hf
  filter_upwards [hf] with w hw
  exact Prod.ext rfl (congrArg positive hw.symm)

theorem gridView_rate (hT : D.T = 1) (U : Proc S ℝ) (hb : MeasurePreserving b S.P Q)
    (hf : LabelReads M γ Y F b) :
    limitDrift (unitReference M hT) F S.P b (gridView U) =ᵐ[S.P.prod dt₁]
      fun w ↦ terminalRate M γ (limitRow F S.P b (gridView U)) (w.2,U w.2 w.1,Y w.2 w.1) := by
  refine (limitDrift_ae _ F hb _).trans ?_
  rw [unitReference_active]
  unfold LabelReads at hf
  filter_upwards [hf] with w hw
  rw [hw]
  rfl

end LSV.BernsteinGrid
