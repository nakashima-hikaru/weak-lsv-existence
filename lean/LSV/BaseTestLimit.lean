module

public import LSV.FixedBase
public import LSV.GridOccupation

@[expose] public section

/-!
# §7. Base test limit (baseTestLimit)

The reference time law L can in particular be normalized Lebesgue time.
The order of arguments of Ψ is coordinate, time, then base. A continuous
test on the strip [0,1] extends to the real state by clipping the first
argument. The fixed-base estimate also applies at a single time.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval BoundedContinuousFunction

namespace LSV.GridStop

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z]
  {μ : ℕ → ProbabilityMeasure (SkorokhodD01 × Z)}
  {ν : ProbabilityMeasure (SkorokhodD01 × Z)}
  {Q : ProbabilityMeasure Z}

def timeTest (L : ProbabilityMeasure I) (V : ProbabilityMeasure (SkorokhodD01 × Z))
    (Ψ : (ℝ × I × Z) →ᵇ ℝ) (w : I × Z → ℝ) :=
  ∫ p, Ψ (p.2.1 p.1, p.1, p.2.2) * w (p.1, p.2.2)
    ∂(L.prod V : Measure (I × SkorokhodD01 × Z))

lemma test_as_observed (L : ProbabilityMeasure I)
    (V : ProbabilityMeasure (SkorokhodD01 × Z))
    (Ψ : (ℝ × I × Z) →ᵇ ℝ) {w : I × Z → ℝ} (hw : Measurable w) :
    FixedBase.test (observed L V) Ψ Prod.snd w = timeTest L V Ψ w :=
  integral_map observable.aemeasurable
    (Ψ.continuous.measurable.mul (hw.comp measurable_snd)).aestronglyMeasurable

theorem baseTestLimit (L : ProbabilityMeasure I)
    (hμ : Tendsto μ atTop (𝓝 ν))
    (hc : ∀ᵐ w ∂(ν : Measure (SkorokhodD01 × Z)), Continuous w.1)
    (hQ : ∀ n, (μ n).map Prod.snd = Q) (hν : ν.map Prod.snd = Q)
    (Ψ : (ℝ × I × Z) →ᵇ ℝ) {u : ℕ → I × Z → ℝ} {z : I × Z → ℝ}
    (hu : ∀ n, Measurable (u n)) (hub : ∀ n b, u n b ∈ Icc (0:ℝ) 1)
    (hz : Measurable z) (hzb : ∀ b, z b ∈ Icc (0:ℝ) 1)
    (hconv : TendstoInMeasure (L.prod Q : Measure (I × Z)) u atTop z) :
    Tendsto (fun n ↦ timeTest L (μ n) Ψ (u n)) atTop (𝓝 (timeTest L ν Ψ z)) := by
  have h := FixedBase.moving_test_limit (Q := L.prod Q) (p := Prod.snd)
    (occupation_tendsto L hμ hc) continuous_snd (fun n ↦ by rw [observed_base, hQ])
    (by rw [observed_base, hν]) Ψ (fun n ↦ FixedBase.unit_integrable (hu n) (hub n))
    (FixedBase.unit_integrable hz hzb) (FixedBase.unit_L1 hu hub hz hzb hconv)
  simp only [test_as_observed L ν Ψ hz, fun n ↦ test_as_observed L (μ n) Ψ (hu n)] at h
  exact h

end LSV.GridStop
