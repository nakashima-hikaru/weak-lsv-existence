module

public import Lane_Product.CellTransfer

@[expose] public section

/-!
# §8. Product comparison assuming only segment data and projections.

There is no two-scale hypothesis on any projected row.  The two
convergence inputs concern only the marks on the fixed second marginal.
-/
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal unitInterval
namespace LSV.ProductMeasure.Spread
open BernsteinGrid Forward

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] {time : ℝ → I} {T : ℝ} {q : ℝ → ProbabilityMeasure ℝ}
  {hq : Measurable q} {w : Point → ℝ}
  {μ : ℕ → ProbabilityMeasure (SkorokhodD01 × Z)}
  {ν : ProbabilityMeasure (SkorokhodD01 × Z)}
  {q₀ : I → ProbabilityMeasure ℝ} {Q₀ : ProbabilityMeasure Z}
  {n : ℕ → ℕ}

/-- For one fixed bounded factor test. The subsequence indices for the
fine generations need not match the coarse labels or the degrees. -/
theorem Input.product_limsup_charged
    (h : Input T q hq w) (hn : ∀ i, 2 ≤ n i) (hn' : Tendsto n atTop atTop)
    (hc : GridStop.ContinuousLimit q₀ Q₀ μ ν) (ht : Measurable time)
    {Rj Pj : ℕ → Point → ℝ} {R P : Point → ℝ}
    {Rco Pco : ℕ → ℕ → Point → ℝ} {rco : ℕ → Point → ℝ}
    {z : (m : ℕ) → Fin (2^m) → Z → ℝ} (hz : ∀ m i, UnitRow (z m i))
    {fco : ℕ → ℝ × Z → ℝ}
    (he : ∀ m i, ∀ t ∈ openCell T m i, ∀ y, fco m (t,y) = z m i y)
    (hRj : ∀ j, UnitRow (Rj j)) (hPj : ∀ j, UnitRow (Pj j))
    (hR : UnitRow R) (hRc : ∀ m j, UnitRow (Rco m j))
    (hPc : ∀ m j, UnitRow (Pco m j)) (hrc : ∀ m, UnitRow (rco m))
    (hW : RowWeakStar (law (occ T q hq) w) Pj P)
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    {M : (j : ℕ) → Measure (Ω j)} [∀ j, IsProbabilityMeasure (M j)]
    {K : (j : ℕ) → ℝ × Ω j → Node (n j)} {Y : (j : ℕ) → Ω j → Z}
    {A D : (j : ℕ) → ℝ × Ω j → ℝ}
    {f : ℝ × Z → ℝ} {fj : ℕ → ℝ × Z → ℝ}
    (hK : ∀ j, Measurable (K j))
    (hY : ∀ j, MeasurePreserving (Y j) (M j) (Q₀ : Measure Z))
    (ha : ChargedRows T (spatialL q w) M K Y A fj fco Rj Rco)
    (hd : ChargedRows T (spatialL q w) M K Y D fj fco Pj Pco)
    (hf : UnitRow f) (hfj : ∀ j, UnitRow (fj j)) (hfc : ∀ m, UnitRow (fco m))
    (hj : Tendsto (fun j => ∫ x, |fj j x - f x| ∂onTime T (Q₀ : Measure Z))
      atTop (𝓝 0))
    (hl : Tendsto (fun m => ∫ x, |fco m x - f x| ∂onTime T (Q₀ : Measure Z))
      atTop (𝓝 0))
    (hproj : Projected T time ν (occ T q hq) f R)
    (ho : ∀ m, Projected T time ν (occ T q hq) (fco m) (rco m))
    (hb : ∀ m l, ∀ᶠ j in atTop, BlockCover time (μ j) (hz m l) (n j)
      (gridQ T q (n j)) (gridF T (spatialL q w) (n j)) (gridH T (spatialL q w) (n j))
      (Rco m j) (Pco m j) (openCell T m l))
    (ζ : Point → ℝ) (hζ : Integrable ζ (law (occ T q hq) w))
    (hζ₀ : ∀ᵐ x ∂law (occ T q hq) w, 0 ≤ ζ x) :
    limsup (fun j => ∫ x, ζ x * (Rj j x * Pj j x) ∂law (occ T q hq) w) atTop ≤
      ∫ x, ζ x * (R x * P x) ∂law (occ T q hq) w := by
  exact h.product_limsup hn hn' hc ht hz he hRj hPj hR hRc hPc hrc hW
    (h.row_twoScale hn hn' hK hY ha hRj hRc hf hfj hfc hj hl)
    (h.row_twoScale hn hn' hK hY hd hPj hPc hf hfj hfc hj hl)
    (hproj.twoScale h.measurable h.nonneg h.integrable ho ht hc.base hf hfc hR hrc hl)
    ho hb ζ hζ hζ₀

end LSV.ProductMeasure.Spread
