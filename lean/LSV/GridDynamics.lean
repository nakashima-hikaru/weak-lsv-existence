module

public import LSV.ShortClock
public import LSV.StoppedIsometry
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# §7. Sampling integrable rates

This file passes from integrability of the rate on the full product to
stopped integrability. Rates are in unit-interval time after rescaling
the original deterministic horizon, with zeros outside the horizon.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace LSV.GridStop

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration I m} {τ : Ω → I} {a d : Ω → ℝ → ℝ}

def rateLaw (P : Measure Ω) := P.prod (volume.restrict (Ioc (0:ℝ) 1))

lemma stopped_measurable (hτ : IsFiniteStoppingTimeOn ℱ τ) : Measurable τ :=
  measurable_of_Iic fun t ↦ ℱ.le t _ (hτ.measurableSet_le t)

omit [IsFiniteMeasure P] in
lemma sampled_clock_integrable (hI : Integrable (Function.uncurry d) (rateLaw P))
    (hτ : IsFiniteStoppingTimeOn ℱ τ) : Integrable (fun ω ↦ clock (d ω) (τ ω)) P := by
  have hm : MeasurableSet {z : Ω × ℝ | z.2 ∈ Ioc 0 (τ z.1 : ℝ)} :=
    (measurableSet_lt (measurable_const (a := (0:ℝ)))
      (measurable_snd (α := Ω) (β := ℝ))).inter
      (measurableSet_le measurable_snd
        ((stopped_measurable hτ).comp measurable_fst).subtype_val)
  have hi := hI.indicator hm
  unfold rateLaw at hi
  apply hi.integral_prod_left.congr
  refine Eventually.of_forall fun ω ↦ ?_
  change (∫ t in Ioc (0:ℝ) 1, (Ioc 0 (τ ω : ℝ)).indicator (d ω) t) = _
  rw [integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right (τ ω).property.2)]
  rfl

omit [IsFiniteMeasure P] in
lemma tail_mean_integrable (hI : Integrable (Function.uncurry d) (rateLaw P))
    (hm : Measurable (Function.uncurry d)) (K : ℝ) :
    Integrable (fun ω ↦ rateTail (d ω) K) P := by
  have hi := hI.indicator (measurableSet_lt (measurable_const (a := K)) hm)
  unfold rateLaw at hi
  exact hi.integral_prod_left

/-- The deterministic-time hypotheses used in §7 for a single delayed grid.
The filtration may depend on the grid; no optional sampling at random times
and no tightness are postulated. -/
structure Dynamics (P : Measure Ω) (ℱ : Filtration I m) (X : Ω → SkorokhodD01) where
  d : Ω → ℝ → ℝ
  a : Ω → ℝ → ℝ
  M : I → Ω → ℝ
  measurable_d : Measurable (Function.uncurry d)
  integrable_d : Integrable (Function.uncurry d) (rateLaw P)
  integrable_a : Integrable (Function.uncurry a) (rateLaw P)
  nonnegative : ∀ ω t, 0 ≤ d ω t
  bracket_le : ∀ ω t, a ω t ≤ 2 * d ω t
  bounded : ∀ᵐ ω ∂P, ∀ t, X ω t ∈ Icc (0:ℝ) 1
  paths : Measurable X
  adapted : ∀ t, Measurable[ℱ t] (fun ω ↦ X ω t)
  increment : ∀ᵐ ω ∂P, ∀ t,
    M t ω = X ω t - X ω 0 + clock (d ω) t
  mart : Martingale M ℱ P
  square : Martingale (fun t ω ↦ (M t ω)^2 - clock (a ω) t) ℱ P

end LSV.GridStop
