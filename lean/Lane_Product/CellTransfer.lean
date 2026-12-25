module

public import Lane_Product.CellRepresentation
public import Lane_Product.LimitCharge

@[expose] public section

/-!
# §8. Uniform transfer from actual cell slices and rate tails.

Only the time-labelled second marginal must stay fixed. The price
observations can be realized on changing probability spaces.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace LSV.ProductMeasure.Spread
open BernsteinGrid

variable {Z : Type*} [MeasurableSpace Z]
  {T : ℝ} {q : ℝ → ProbabilityMeasure ℝ} {hq : Measurable q}
  {w : ST → ℝ} {n : ℕ → ℕ} {Q₀ : ProbabilityMeasure Z}
  {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
  {P : (j : ℕ) → Measure (Ω j)} [∀ j, IsProbabilityMeasure (P j)]
  {K : (j : ℕ) → ℝ × Ω j → Node (n j)} {Y : (j : ℕ) → Ω j → Z}
  {D : (j : ℕ) → ℝ × Ω j → ℝ}
  {f : ℝ × Z → ℝ} {fj fc : ℕ → ℝ × Z → ℝ}
  {Rj : ℕ → ST → ℝ} {Rc : ℕ → ℕ → ST → ℝ}

def mark {Ω : Type*} (Y : Ω → Z) (f : ℝ × Z → ℝ) (z : ℝ × Ω) := f (z.1,Y z.2)

structure ChargedRows (T : ℝ) (L : ℝ → Measure ℝ)
    (P : (j : ℕ) → Measure (Ω j)) (K : (j : ℕ) → ℝ × Ω j → Node (n j))
    (Y : (j : ℕ) → Ω j → Z) (D : (j : ℕ) → ℝ × Ω j → ℝ)
    (fj fc : ℕ → ℝ × Z → ℝ) (Rj : ℕ → ST → ℝ) (Rc : ℕ → ℕ → ST → ℝ) : Prop where
  int : ∀ j, Integrable (D j) (onTime T (P j))
  meas : ∀ j, Measurable (D j)
  nonneg : ∀ j, ∀ᵐ x ∂onTime T (P j), 0 ≤ D j x
  tails : RateTails (fun j => onTime T (P j)) D
  actual : ∀ j, Charged (P j) T L (K j) (D j) (mark (Y j) (fj j)) (Rj j)
  coarse : ∀ m, ∀ᶠ j in atTop,
    Charged (P j) T L (K j) (D j) (mark (Y j) (fc m)) (Rc m j)

theorem Input.row_twoScale
    (h : Input T q hq w) (hn : ∀ i, 2 ≤ n i) (hn' : Tendsto n atTop atTop)
    (hK : ∀ j, Measurable (K j))
    (hY : ∀ j, MeasurePreserving (Y j) (P j) (Q₀ : Measure Z))
    (hc : ChargedRows T (spatialL q w) P K Y D fj fc Rj Rc)
    (hr : ∀ j, UnitRow (Rj j)) (hrc : ∀ m j, UnitRow (Rc m j))
    (hf : UnitRow f) (hfj : ∀ j, UnitRow (fj j)) (hfc : ∀ m, UnitRow (fc m))
    (hj : Tendsto (fun j => ∫ x, |fj j x - f x| ∂onTime T (Q₀ : Measure Z))
      atTop (𝓝 0))
    (hl : Tendsto (fun m => ∫ x, |fc m x - f x| ∂onTime T (Q₀ : Measure Z))
      atTop (𝓝 0)) :
    TwoScale (law (occ T q hq) w) Rj Rc := by
  have h₀ (j) : 0 < n j := lt_of_lt_of_le (by decide) (hn j)
  have hd := (h.convergence hn hn').drift
  have hL := law_density (fluxdensities h.length h.support h.measurable
    h.nonneg h.integrable h.weak)
  have hb (j) := (MeasurePreserving.id (timeVol T)).prod (hY j)
  have hi (j) := hGrid_int h.support h.measurable h.nonneg h.integrable (h₀ j)
  refine twoScale_transfer (Ω := fun j => ℝ × Ω j)
    (A := fun j => cellAverage (h₀ j) (hK j))
    (P := fun j => onTime T (P j)) (b := fun j => Prod.map id (Y j))
    (μ := volume) (H := drift T (occ T q hq) w) hL hd.measurable
    (Eventually.of_forall hd.nonneg) hd.integrable hd.each ?_ hr hrc hb hc.int
    hc.meas hc.nonneg hc.tails hf hfj hfc hj hl ?_ ?_
  · simpa only [abs_sub_comm (drift T (occ T q hq) w _) _] using hd.limit
  · intro j
    exact (hc.actual j).represents (h₀ j) (hK j) (hc.int j) (hi j)
      ((hfj j).comp (hb j).measurable) (hr j)
  · intro m
    filter_upwards [hc.coarse m] with j hh
    exact hh.represents (h₀ j) (hK j) (hc.int j) (hi j)
      ((hfc m).comp (hb j).measurable) (hrc m j)

end LSV.ProductMeasure.Spread
