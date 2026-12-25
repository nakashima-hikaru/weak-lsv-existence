module

public import Lane_Product.SpreadWindow

@[expose] public section

/-!
# §5 → §8. The genuine Bernstein reference supplies both flux inputs.

The assumptions are exactly those of `BernsteinGrid.gridconv`, with
an arbitrary diverging sequence of degrees N≥2. No assumption of
strong L¹ convergence of Qj, or Qj Fj, is introduced.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace LSV.ProductMeasure.Spread
open BernsteinGrid

variable {T : ℝ} {q : ℝ → ProbabilityMeasure ℝ} {w : ST → ℝ}
  {π : Measure ST} {hq : Measurable q}

def price (T : ℝ) (π : Measure ST) := ext T (rootDensity π (spreadRect T))
def fx (T : ℝ) (π : Measure ST) (w : ST → ℝ) :=
  ext T (gridDensity π (spreadRect T) w fCoeff)
def drift (T : ℝ) (π : Measure ST) (w : ST → ℝ) :=
  ext T (gridDensity π (spreadRect T) w hCoeff)
def law (π : Measure ST) (w : ST → ℝ) := weighted π (BernsteinGrid.gridRate w hCoeff)

def gridQ (T : ℝ) (q : ℝ → ProbabilityMeasure ℝ) (N : ℕ) := ext T (qGrid N q)
def gridF (T : ℝ) (L : ℝ → Measure ℝ) (N : ℕ) := ext T (fGrid N L)
def gridH (T : ℝ) (L : ℝ → Measure ℝ) (N : ℕ) := ext T (hGrid N L)

/-- Finite reference law from the same integrability as in §5. -/
theorem law_finite (hi : Integrable w π) (hw : ∀ x, 0 ≤ w x) :
    IsFiniteMeasure (law π w) :=
  weighted_finite (gridRate_int hi hCoeff) (gridRate_nn hw hCoeff_nonneg)

theorem law_density {K : ℝ} (hf : FluxDensities π (spreadRect T) w K) :
    law π w = weighted volume (drift T π w) := by
  rw [drift,ext_weight]
  exact hf.lambda.symm

theorem fx_ac {K : ℝ} (hf : FluxDensities π (spreadRect T) w K)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) :
    weighted (spreadRect T) (gridDensity π (spreadRect T) w fCoeff) ≪ law π w := by
  rw [law,← hf.lambda]
  apply weighted_ac_of_pos (gridDensity_meas _ _ hm fCoeff) (gridDensity_meas _ _ hm hCoeff)
  filter_upwards [hf.formula] with z hz h
  have h₀ := gridDensity_nn π (spreadRect T) hw hCoeff_nonneg z
  exact lt_of_le_of_ne h₀ fun he => by rw [hz.2,← he,mul_zero] at h; exact (lt_irrefl _) h

theorem reference [IsFiniteMeasure π] {K : ℝ} (hf : FluxDensities π (spreadRect T) w K)
    (hs : ∀ᵐ x ∂π, x ∈ window T)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w π) :
    Reference (law π w) π (π.singularPart (spreadRect T))
      (price T π) (fx T π w) (drift T π w) := by
  refine ⟨?_,?_,ext_singular hs,ext_meas _ (rootDensity_meas _ _),
    ext_nn _ (density_nonneg _ _),ext_int (density_integrable _ _),
    ext_meas _ (gridDensity_meas _ _ hm fCoeff),ext_int (gridDensity_int hm hw hi fCoeff),
    ext_meas _ (gridDensity_meas _ _ hm hCoeff),ext_int (gridDensity_int hm hw hi hCoeff),?_⟩
  · change law π w ≪ weighted volume (fun x => price T π x * fx T π w x)
    rw [price,fx,ext_mul,ext_weight]
    exact hf.ac_right
  · change π = weighted volume (price T π) + _
    rw [price,ext_weight]
    exact hf.split.symm
  · rw [price,fx,ext_mul]
    exact ext_int hf.integrable

/-- The hypotheses used for the cell estimates. -/
structure Input (T : ℝ) (q : ℝ → ProbabilityMeasure ℝ) (hq : Measurable q)
    (w : ST → ℝ) : Prop where
  length : 0 ≤ T
  support : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1
  measurable : Measurable w
  nonneg : ∀ x, 0 ≤ w x
  integrable : Integrable w (occ T q hq)
  weak : WeakFP T q (spatialL q w)

theorem Input.reference (h : Input T q hq w) :
    Reference (law (occ T q hq) w) (occ T q hq) ((occ T q hq).singularPart (spreadRect T))
      (price T (occ T q hq)) (fx T (occ T q hq) w) (drift T (occ T q hq) w) :=
  Spread.reference (fluxdensities h.length h.support h.measurable h.nonneg h.integrable h.weak)
    (occ_window hq h.support) h.measurable h.nonneg h.integrable

theorem trunc_ext (T : ℝ) (q : ℝ → ProbabilityMeasure ℝ) (L : ℝ → Measure ℝ)
    (π : Measure ST) (w : ST → ℝ) (n : ℕ) :
    (fun x => min (gridQ T q n x * gridF T L n x) (price T π x * fx T π w x)) =
      ext T (fun x => min (qGrid n q x * fGrid n L x) (productDensity π (spreadRect T) w x)) := by
  funext x
  by_cases hx : x ∈ window T <;>
    simp [gridQ,gridF,price,fx,ext,productDensity,hx]

theorem Input.convergence (h : Input T q hq w) {n : ℕ → ℕ}
    (hn : ∀ i, 2 ≤ n i) (hn' : Tendsto n atTop atTop) :
    GridFlux (law (occ T q hq) w) (fun i => gridQ T q (n i))
      (fun i => gridF T (spatialL q w) (n i)) (fun i => gridH T (spatialL q w) (n i))
      (price T (occ T q hq)) (fx T (occ T q hq) w) (drift T (occ T q hq) w)
      (fun i => (n i : ℝ)⁻¹) := by
  have h₀ (i : ℕ) : 0 < n i := lt_of_lt_of_le (by decide) (hn i)
  have hs := h.support
  have hm := h.measurable
  have hw := h.nonneg
  have hi := h.integrable
  have hF := fluxdensities h.length hs hm hw hi h.weak
  obtain ⟨hH,hf,hC⟩ := gridconv h.length hs hm hw hi h.weak
  have hE (i : ℕ) := (gridEnergyBound_cells h.length hs hm hw hi h.weak (hn i)).1
  refine ⟨fun i => inv_pos.mpr (by exact_mod_cast h₀ i),
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn'),?_,?_,?_,?_⟩
  · exact ext_sequence (gridDensity_nn _ _ hw fCoeff_nonneg) (gridDensity_meas _ _ hm fCoeff)
      (gridDensity_int hm hw hi fCoeff)
      (fun i => fGrid_int hs hm hw hi (h₀ i)) (hf.comp hn') (fx_ac hF hm hw)
  · exact ext_sequence (gridDensity_nn _ _ hw hCoeff_nonneg) (gridDensity_meas _ _ hm hCoeff)
      (gridDensity_int hm hw hi hCoeff)
      (fun i => hGrid_int hs hm hw hi (h₀ i)) (hH.comp hn')
      (Measure.absolutelyContinuous_of_le hF.lambda.le)
  · intro i
    rw [gridQ,gridF,ext_mul]
    exact ext_int (hE i)
  · rw [funext fun i => trunc_ext T q (spatialL q w) (occ T q hq) w (n i)]
    rw [price,fx,ext_mul]
    exact ext_sequence (productDensity_nn _ _ hw) (productDensity_meas _ _ hm)
      hF.integrable (fun i => (hE i).inf hF.integrable) (hC.comp hn') hF.ac_left

end LSV.ProductMeasure.Spread
