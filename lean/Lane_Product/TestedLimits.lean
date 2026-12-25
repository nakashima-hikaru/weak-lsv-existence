module

public import Lane_Product.RowExtraction

@[expose] public section

/-!
# §8. Product comparison from the integrated forms of the grid limits

The chain below includes extraction, upper density identification,
cancellation of the reference flux, removal of the coarse weight and
passage to an arbitrary nonnegative integrable test. It does not assume
that the product of two weak-star limits is their weak-star product.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace LSV.ProductMeasure
open Forward

/-- The §5 reference data, extended by zero outside the clock interval.
Absolute continuity of q is not among the assumptions. -/
structure Reference (Λ q ξ : Measure Point) (Q F H : Point → ℝ) : Prop where
  flux : Λ ≪ volume.withDensity (fun x => ENNReal.ofReal (Q x * F x))
  occupation : q = volume.withDensity (fun x => ENNReal.ofReal (Q x)) + ξ
  singular : (volume : Measure Point) ⟂ₘ ξ
  measurable_Q : Measurable Q
  nonneg_Q : ∀ x, 0 ≤ Q x
  integrable_Q : Integrable Q
  measurable_F : Measurable F
  integrable_F : Integrable F
  measurable_H : Measurable H
  integrable_H : Integrable H
  integrable_QF : Integrable (fun x => Q x * F x)

/-- An open slab cover at one coarse level. The varying finite
partition can be indexed by any countable type (including ℕ with
empty slabs). Endpoints are outside the cover but are Λ-null. -/
structure Slabs {ι : Type*} (Λ : Measure Point)
    (I J : ι → Set ℝ) (C : ι → Point → ℝ) : Prop where
  time_open : ∀ i, IsOpen (I i)
  price_open : ∀ i, IsOpen (J i)
  cover : ∀ᵐ x ∂Λ, ∃ i, x ∈ I i ×ˢ J i
  cumulative : ∀ i, Cumulative (C i)

variable {Λ q ξ : Measure Point} [IsFiniteMeasure Λ] [IsFiniteMeasure ξ]
  {Q F H : Point → ℝ} {rj pj : ℕ → Point → ℝ} {r : Point → ℝ}

/-- These are just the primitive test, product test, and CDF derivative
test at limits of the *actual* rows, not at arbitrary formal p and χ.
The limit CDF at a fixed coarse label is independent of extraction. -/
def TestedLimits {ι : Type*} (Λ q : Measure Point) (Q F H : Point → ℝ)
    (I J : ι → Set ℝ) (C : ι → Point → ℝ) (rj pj : ℕ → Point → ℝ)
    (r : Point → ℝ) : Prop :=
  ∀ (s : ℕ → ℕ) (p χ : Point → ℝ), StrictMono s → UnitRow p → UnitRow χ →
    RowWeakStar Λ (fun j => pj (s j)) p →
    RowWeakStar Λ (fun j x => rj (s j) x * pj (s j) x) χ →
    ∀ i, CoarseTests (C i) Q F H r p χ q (I i) (J i)

theorem pairedLimits_of_tests {ι : Type*} [Countable ι]
    {I J : ι → Set ℝ} {C : ι → Point → ℝ}
    (href : Reference Λ q ξ Q F H) (hsl : Slabs Λ I J C)
    (hrj : ∀ j, UnitRow (rj j)) (hpj : ∀ j, UnitRow (pj j)) (hr : UnitRow r)
    (he : TestedLimits Λ q Q F H I J C rj pj r) :
    PairedLimits Λ rj pj r := by
  apply pairedLimits_of_bounds hrj hpj
  intro s p χ hs hp hc hw₁ hw₂
  exact product_comparison hsl.time_open hsl.price_open hsl.cover
    href.flux href.occupation href.singular href.measurable_Q href.nonneg_Q
    href.integrable_Q href.measurable_F href.integrable_F href.measurable_H
    href.integrable_H href.integrable_QF hr hp hc hsl.cumulative
    (he s p χ hs hp hc hw₁ hw₂)

/-- Exactly the limsup input for one continuous test f of Theorem 4.1.
The abbreviation Rj means R_j(f) and Pj means Π_j(f). The array Rco n j
means the conditional expectation of f of the coarse weight n at grid j,
extended arbitrarily into [0,1] when j precedes n; similarly for Pco. -/
theorem product_limsup_of_tests
    {ι : ℕ → Type*} [∀ n, Countable (ι n)]
    {I J : (n : ℕ) → ι n → Set ℝ} {C : (n : ℕ) → ι n → Point → ℝ}
    {Rj Pj : ℕ → Point → ℝ} {R P : Point → ℝ}
    {Rco Pco : ℕ → ℕ → Point → ℝ} {rco : ℕ → Point → ℝ}
    (href : Reference Λ q ξ Q F H) (hsl : ∀ n, Slabs Λ (I n) (J n) (C n))
    (hRj : ∀ j, UnitRow (Rj j)) (hPj : ∀ j, UnitRow (Pj j))
    (hR : UnitRow R) (hRc : ∀ n j, UnitRow (Rco n j))
    (hPc : ∀ n j, UnitRow (Pco n j)) (hrc : ∀ n, UnitRow (rco n))
    (hW : RowWeakStar Λ Pj P)
    (hA : CoarseApprox Λ Rj Pj R Rco Pco rco)
    (he : ∀ n, TestedLimits Λ q Q F H (I n) (J n) (C n) (Rco n) (Pco n) (rco n))
    (ζ : Point → ℝ) (hζ : Integrable ζ Λ) (hζ₀ : ∀ᵐ x ∂Λ, 0 ≤ ζ x) :
    limsup (fun j => ∫ x, ζ x * (Rj j x * Pj j x) ∂Λ) atTop ≤
      ∫ x, ζ x * (R x * P x) ∂Λ :=
  product_limsup hRj hPj hR hRc hPc hrc hW hA
    (fun n => pairedLimits_of_tests href (hsl n) (hRc n) (hPc n) (hrc n) (he n))
    ζ hζ hζ₀

end LSV.ProductMeasure
