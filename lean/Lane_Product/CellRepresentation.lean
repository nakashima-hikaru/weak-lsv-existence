module

public import Lane_Product.GridAverager

@[expose] public section

/-!
# Section 8. From time-slice weighted masses to row identities.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace LSV.ProductMeasure.Spread
open BernsteinGrid

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {T : ℝ} {L : ℝ → Measure ℝ} {K : ℝ × Ω → Node N}
  {D f : ℝ × Ω → ℝ} {r : ST → ℝ}

abbrev onTime (T : ℝ) (P : Measure Ω) := (timeVol T).prod P

/-- Charged nodes for the raw row (D is the reference rate)
or the biased row (D is the marked rate). -/
def Charged (P : Measure Ω) (T : ℝ) (L : ℝ → Measure ℝ) (K : ℝ × Ω → Node N)
    (D f : ℝ × Ω → ℝ) (r : ST → ℝ) :=
  ∀ᵐ t ∂timeVol T, CellCharge P (fun w => K (t,w))
    (fun w => D (t,w) * f (t,w)) (H (L t) N) (fun y => r (t,y))

theorem gridH_pair (T : ℝ) (L : ℝ → Measure ℝ) (N : ℕ) (g r : ST → ℝ) :
    (∫ x, g x * (gridH T L N x * r x)) =
      ∫ x, g x * (hGrid N L x * r x) ∂spreadRect T := by
  have he : (fun x => g x * (gridH T L N x * r x)) =
      (window T).indicator (fun x => g x * (hGrid N L x * r x)) := by
    funext x
    by_cases hx : x ∈ window T <;> simp [gridH,ext,hx]
  rw [he,integral_indicator (window_meas T),window_restrict]

theorem Charged.represents [IsFiniteMeasure P] (h : Charged P T L K D f r)
    (hN : 0 < N) (hK : Measurable K) (hD : Integrable D (onTime T P))
    (hH : Integrable (hGrid N L) (spreadRect T)) (hf : UnitRow f) (hr : UnitRow r) :
    RepresentsRow volume (onTime T P) (cellAverage hN hK) (gridH T L N) D f r := by
  intro g hg
  have hi := hf.mul_right hD
  have hA := (cellAverage hN hK).preserve g hg
  rw [gridH_pair,integral_prod _ (hg.mul_left (hr.mul_right hH)),
    integral_prod _ (hA.mul_left hi)]
  apply integral_congr_ae
  filter_upwards [h,hi.prod_right_ae] with t ht hi'
  exact ht.identity (hK.comp (measurable_const.prodMk measurable_id)) hi' hg t

end LSV.ProductMeasure.Spread
