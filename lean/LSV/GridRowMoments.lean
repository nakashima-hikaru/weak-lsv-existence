module

public import LSV.GridRowPair

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped NNReal unitInterval
namespace LSV.BernsteinGrid.Block
open Arrows
variable {ι : Type*} [Fintype ι] {N : ℕ} (B : Block ι N)

theorem Hrow_mart (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) :
    Martingale (fun t ↦ B.Hrow i k₀ κ (B.time t)) B.historyI (B.law i) :=
  B.restrict_mart ((B.good_norm i k₀ hκ).martingale measurable_fst)

theorem Hrow_bracket (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) :
    Martingale (fun t ω ↦ B.Hrow i k₀ κ (B.time t) ω ^ 2 -
      ((B.b - B.s) * (t:ℝ) - ((B.fillClock i k₀ hκ).C t ω : ℝ)))
      B.historyI (B.law i) := by
  have hc : (fun (t : I) ω ↦ (B.b - B.s) * (t:ℝ) - ((B.fillClock i k₀ hκ).C t ω : ℝ))
      = B.charge i k₀ κ := by
    funext t ω
    rw [B.fill_val]
    unfold time
    ring
  have H : Martingale (fun t ω ↦ B.Hrow i k₀ κ (B.time t) ω ^ 2 - B.charge i k₀ κ t ω)
      B.historyI (B.law i) := B.restrict_mart
    ((B.good_norm i k₀ hκ).martingale_squared measurable_fst (B.marks i).nonatomic
      (B.norm_bound i k₀ hκ))
  rw [← hc] at H
  exact H

def rootSum (i : ι) (k₀ : Node N) (κ : ℝ) (t : ℝ) (ω : Cloud N) :=
  ∫ u in Ioc B.s t, activeRoot κ (B.variance i k₀ ω u)

theorem MH_cross (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) :
    Martingale (fun t ω ↦ B.Mrow i k₀ (B.time t) ω * B.Hrow i k₀ κ (B.time t) ω -
      B.rootSum i k₀ κ (B.time t) ω) B.historyI (B.law i) := by
  have he : (fun t ↦ B.rootSum i k₀ κ (B.time t)) =
      (fun t ↦ compensator Prod.fst (B.marks i).clock
        (fun e v ↦ spot k₀ e v * B.normalized i k₀ κ e v) (B.time t)) :=
    funext fun t ↦ funext fun ω ↦ (B.projection_cross i k₀ ω (B.time_mem t).2 hκ).symm
  have hM := (B.good_spot i k₀).martingale_cross (B.good_norm i k₀ hκ)
    measurable_fst (B.marks i).nonatomic (spot_bound k₀) (B.norm_bound i k₀ hκ)
  let Y (t : I) ω := B.Mrow i k₀ (B.time t) ω * B.Hrow i k₀ κ (B.time t) ω
  change Martingale (Y - (fun t ↦ B.rootSum i k₀ κ (B.time t))) _ _
  rw [he]
  exact B.restrict_mart hM

end LSV.BernsteinGrid.Block
