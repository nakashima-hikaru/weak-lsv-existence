module

public import Lane_Product.WeightedPath
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

/-!
# §8. The two cumulative functions and the integrated grid comparison.

The canonical paths are evaluated at a deterministic clock `time`.
A coarse label is a measurable unit weight on the common base. The only
weighted inputs are the exact *mesh* balances and the occupation identity
for the limiting conditional mean. No postulated weak limits of products
or their spatial derivatives enter the result.
-/
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal unitInterval
namespace LSV.ProductMeasure
open Forward GridStop

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] {z : Z → ℝ}
  {μ : ℕ → ProbabilityMeasure (SkorokhodD01 × Z)}
  {ν : ProbabilityMeasure (SkorokhodD01 × Z)}
  {q₀ : I → ProbabilityMeasure ℝ} {Q₀ : ProbabilityMeasure Z}
  {time : ℝ → I}

def evalPath (time : ℝ → I) (v : ℝ × SkorokhodD01 × Z) := v.2.1 (time v.1)

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem measurable_evalPath (ht : Measurable time) :
    Measurable (evalPath (Z := Z) time) :=
  joint_eval_measurable.comp (measurable_snd.fst.prodMk (ht.comp measurable_fst))

def labelCDF (time : ℝ → I) (V : ProbabilityMeasure (SkorokhodD01 × Z)) (hz : UnitRow z) :
    Point → ℝ :=
  pathCDF (tilt V hz.snd : Measure (SkorokhodD01 × Z)) (evalPath time)

def slide (S : Point → ℝ) (a : ℝ) (v : Point) := S (v.1,v.2+a)

theorem UnitRow.slide {S : Point → ℝ} (hS : UnitRow S) (a : ℝ) : UnitRow (slide S a) :=
  ⟨hS.measurable.comp (measurable_fst.prodMk (measurable_snd.add_const _)),
    fun v => hS.bound (v.1,v.2+a)⟩

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem labelCDF_unit (ht : Measurable time) (V : ProbabilityMeasure (SkorokhodD01 × Z))
    (hz : UnitRow z) : UnitRow (labelCDF time V hz) :=
  pathCDF_unit _ (measurable_evalPath ht) (tilt_mass_le V hz.snd)

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem labelCDF_eq (ht : Measurable time) (V : ProbabilityMeasure (SkorokhodD01 × Z))
    (hz : UnitRow z) (v : Point) :
    labelCDF time V hz v = (weightedSlice V hz (time v.1) : Measure ℝ).real (Iic v.2) :=
  pathCDF_eq _ (measurable_evalPath ht) v

theorem labelCDF_limit (h : ContinuousLimit q₀ Q₀ μ ν) (ht : Measurable time) (hz : UnitRow z)
    {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) (t s : ℝ) :
    SliceLimit (fun i => slide (labelCDF time (μ i) hz) (d i)) (labelCDF time ν hz) t s := by
  refine ⟨labelCDF_unit ht _ hz,fun i => (labelCDF_unit ht _ hz).slide _,?_⟩
  intro r _
  simp only [slide,labelCDF_eq ht]
  exact moving_cdf_ae (weightedSlice_tendsto h hz (time r))
    (cut := fun i y => y+d i) fun y => by simpa using hd.const_add y

variable {Λ q : Measure Point} {Q F H r : Point → ℝ} {Qj Fj Hj rj pj : ℕ → Point → ℝ}
  {d : ℕ → ℝ} {A B : Set ℝ}

/-- Conditional means are characterized by a weighted occupation
identity on every interior subinterval of a coarse time cell. -/
def LabelOccupation (time : ℝ → I) (V : ProbabilityMeasure (SkorokhodD01 × Z))
    (hz : UnitRow z) (q : Measure Point) (r : Point → ℝ) (A : Set ℝ) :=
  ∀ t s : ℝ, t < s → Icc t s ⊆ A →
    (q.withDensity (fun x => ENNReal.ofReal (r x))).restrict (strip t s) =
      occupation (tilt V hz.snd : Measure (SkorokhodD01 × Z)) (evalPath time) t s

/-- The two half-cell displacements are exact for half-open cells:
at the lower cell boundary the threshold includes the preceding node. -/
def LabelBalances (time : ℝ → I) (μ : ℕ → ProbabilityMeasure (SkorokhodD01 × Z))
    (hz : UnitRow z) (Qj Fj Hj rj pj : ℕ → Point → ℝ) (d : ℕ → ℝ)
    (A B : Set ℝ) :=
  ∀ (v : Point) (s a : ℝ), v.1 < s → Icc v.1 s ⊆ A → 0 < a →
    Icc (v.2-a) (v.2+a) ⊆ B →
    ∀ᶠ i in atTop, Balance (Qj i) (Fj i) (Hj i) (rj i) (pj i)
      (slide (labelCDF time (μ i) hz) (-(d i/2)))
      (slide (labelCDF time (μ i) hz) (d i/2)) (d i) v s a

theorem gridSlab_of_paths (h : ContinuousLimit q₀ Q₀ μ ν) (ht : Measurable time)
    (hz : UnitRow z) (hd : Tendsto d atTop (𝓝 0))
    (ho : LabelOccupation time ν hz q r A)
    (hb : LabelBalances time μ hz Qj Fj Hj rj pj d A B) :
    GridSlab Qj Fj Hj rj pj
      (fun i => slide (labelCDF time (μ i) hz) (-(d i/2)))
      (fun i => slide (labelCDF time (μ i) hz) (d i/2))
      d (labelCDF time ν hz) (q.withDensity (fun x => ENNReal.ofReal (r x))) A B := by
  have hd₂ : Tendsto (fun i => d i/2) atTop (𝓝 0) := by simpa using hd.div_const 2
  have hd₁ : Tendsto (fun i => -(d i/2)) atTop (𝓝 0) := by simpa using hd₂.neg
  constructor
  intro v s a hv ha h₀ hb'
  exact ⟨labelCDF_limit h ht hz hd₁ _ _,labelCDF_limit h ht hz hd₂ _ _,hb v s a hv ha h₀ hb',
    cdf_derivative (measurable_evalPath ht) (ho _ _ hv ha) h₀⟩

theorem testedLimits_of_paths [IsFiniteMeasure Λ] {ι : Type*} {A B : ι → Set ℝ}
    (h : ContinuousLimit q₀ Q₀ μ ν) (ht : Measurable time)
    {w : ι → Z → ℝ} (hw : ∀ l, UnitRow (w l))
    (hf : GridFlux Λ Qj Fj Hj Q F H d)
    (hrj : ∀ i, UnitRow (rj i)) (hpj : ∀ i, UnitRow (pj i))
    (ho : ∀ l, LabelOccupation time ν (hw l) q r (A l))
    (hb : ∀ l, LabelBalances time μ (hw l) Qj Fj Hj rj pj d (A l) (B l)) :
    TestedLimits Λ q Q F H A B (fun l => labelCDF time ν (hw l)) rj pj r :=
  testedLimits_of_grid hf hrj hpj (fun l =>
    gridSlab_of_paths h ht (hw l) hf.mesh (ho l) (hb l))

end LSV.ProductMeasure
