module

public import Lane_Flux.PairAssembly
public import Lane_RateUI.Extraction

@[expose] public section

/-!
# §7–8. The chart theorem on the actual completed price and factor space
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal Classical unitInterval
namespace LSV.BernsteinGrid

open LSV.Young LSV.GridKernel LSV.Coordinates LSV.Identification
open LSV.RigidityGrid LSV.RateControl LSV.GridStop LSV.RateApprox
open LSV.RateControl.Input

variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
    {C : Encoding N M} {ν : Joint d r} {f : Feed C} {Vj : ℕ → Joint d r}

abbrev MarketLimit (M : Market D) (C : Encoding N M) (Vj : ℕ → Joint d r) (ν : Joint d r) :=
  ContinuousLimit (fun t ↦ marketQ M t) C.Q Vj ν

theorem MarketLimit.prices (L : MarketLimit M C Vj ν) (hT : D.T = 1) :
    ∀ t ∈ Icc 0 D.T, (basis ν).P.map (price ν t) = (M.μ t).map phi := by
  intro t ht
  let t' : I := ⟨t,ht.1,ht.2.trans hT.le⟩
  exact (price_law (C:=C) L t').trans (marketQ_phi M t)

theorem MarketLimit.paths (L : MarketLimit M C Vj ν) (hT : D.T = 1) :
    Paths (basis ν) D.T (price ν) (phi D.x₀) := by
  refine ⟨price_joint ν,fun t _ ↦ price_adapted ν t,?_,
    (price_paths (C:=C) L).mono fun _ h ↦ h.1.continuousOn⟩
  have hm : MeasurableSet {z : ℝ | z = phi D.x₀} := measurableSet_singleton _
  have h0 : Measurable (price ν 0) := (price_joint ν).comp
    (measurable_const.prodMk measurable_id)
  rw [← ae_map_iff h0.aemeasurable (p:=fun z ↦ z = phi D.x₀) hm,
    L.prices hT 0 (left_mem_Icc.mpr D.hT.le),← marketQ_phi,marketQ_map,
    ae_map_iff (marketU_meas M 0).aemeasurable (p:=fun z ↦ z = phi D.x₀) hm]
  exact (marketU_paths M).starts

theorem realized_paths (J : Limit C ν) : Paths (basis ν) D.T (Y ν) D.y₀ :=
  J.paths continuous_fst

theorem realized_weight (f : Feed C) (ν : Joint d r) :
    LabelReads M f.γ (Y ν) f.sequence (basePath ν) :=
  Eventually.of_forall fun _ ↦ rfl

abbrev realizedRow (f : Feed C) (ν : Joint d r) :=
  limitRow f.sequence (basis ν).P (basePath ν) (gridView (S:=basis ν) (price ν))

abbrev realizedRate (f : Feed C) (ν : Joint d r) := terminalRate M f.γ (realizedRow f ν)

theorem realized_grid (L : MarketLimit M C Vj ν) (hT : D.T = 1) :
    ((basis ν).P.prod dt₁).map (fun w ↦ (w.2,price ν w.2 w.1)) = (unitReference M hT).law :=
  gridView_law hT (L.paths hT) (L.prices hT)

theorem realized_rate (f : Feed C) (J : Limit C ν) (hT : D.T = 1) :
    limitDrift (unitReference M hT) f.sequence (basis ν).P (basePath ν)
      (gridView (S:=basis ν) (price ν)) =ᵐ[(basis ν).P.prod dt₁]
        fun w ↦ rate (realizedRate f ν) (price ν) (Y ν) w.2 w.1 :=
  gridView_rate hT (price ν) J.basePreserving (realized_weight f ν)

end LSV.BernsteinGrid
