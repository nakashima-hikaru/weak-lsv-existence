/-
§8. One bounded continuous nonnegative test for both drifts,
with an eventual version and the stated limsup version. No
joint realization of the sample spaces is needed.
-/
module

public import Lane_Rigidity.DriftBound

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology BoundedContinuousFunction unitInterval

namespace LSV.RateApprox
open RateControl Young BernsteinGrid RigidityGrid GridStop

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] {Q : Measure Z} [IsFiniteMeasure Q]
  {R : Reference} {S : Steps Q} {δ K e : ℝ}
  {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
  {p : (j : ℕ) → Measure (Ω j)} [∀ j, IsProbabilityMeasure (p j)]
  {B : (j : ℕ) → Ω j → Z} {u d : (j : ℕ) → Ω j × ℝ → ℝ}
  {g : ST → ℝ}
  {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
  {b : E → Z} {U D : E × ℝ → ℝ}

theorem add_quarters {a b c d r s x : ℝ}
    (ha : a ≤ c + r) (hb : b ≤ d + s) (hc : c + d ≤ x/4)
    (hr : r ≤ x/2) (hs : s ≤ x/4) : a + b ≤ x := by linarith

theorem fluxlimit_at (G : Grid R S p B u d g) (F : Terminal R S P b U D g)
    (he : 0 < e) :
    ∃ ℓ : (ℝ × ℝ × Z) →ᵇ ℝ, (∀ x, 0 ≤ ℓ x) ∧
      ∀ᶠ j in atTop, lossAt (p j) (d j) (u j) (B j) ℓ + lossAt P D U b ℓ ≤ e := by
  have he' : 0 < e / 4 := by positivity
  obtain ⟨δ,K,hδ,hK,hcut⟩ := driftCutoff S G.base G.means G.dmeas G.dint G.dnn G.ui F.drift he'
  obtain ⟨T,hT⟩ := choose_packet R S F.meas hδ hK he'
  have hc := G.cost_tendsto T hδ hK
  have h' : T.bound R S g < e / 2 := by linarith
  refine ⟨T.test,T.nonneg,?_⟩
  filter_upwards [hc.eventually_lt_const h'] with j hj
  exact add_quarters
    (lossAt_bound T hδ hK (G.law j) (G.state j) (G.base j).measurable)
    (lossAt_bound T hδ hK F.drift F.state F.base.measurable) (hcut δ K hδ le_rfl le_rfl j)
    ((G.cut_upper T hδ hK j).trans hj.le) ((F.cut_upper T hδ hK).trans hT)

/-- The version with literal product measures and in-line test evaluation. -/
theorem fluxlimit_eventually (G : Grid R S p B u d g) (F : Terminal R S P b U D g)
    (he : 0 < e) :
    ∃ ℓ : (ℝ × ℝ × Z) →ᵇ ℝ, (∀ x, 0 ≤ ℓ x) ∧
      ∀ᶠ j in atTop,
        (∫ w, |d j w - ℓ (w.2,u j w,B j w.1)| ∂(p j).prod dt₁) +
        (∫ w, |D w - ℓ (w.2,U w,b w.1)| ∂P.prod dt₁) ≤ e :=
  fluxlimit_at G F he

theorem limsup_with_terminal {f : ℕ → ℝ} {a : ℝ} (hf : ∀ j, 0 ≤ f j)
    (h : ∀ᶠ j in atTop, f j + a ≤ e) :
    limsup f atTop + a ≤ e := by
  refine le_sub_iff_add_le.mp (limsup_le_of_le (isCoboundedUnder_le_of_le _ hf) ?_)
  exact h.mono fun _ hj => le_sub_iff_add_le.mpr hj

/-- Equation (fluxlimit). -/
theorem fluxlimit (G : Grid R S p B u d g) (F : Terminal R S P b U D g)
    (n : ℕ) (hn : 0 < n) :
    ∃ ℓ : (ℝ × ℝ × Z) →ᵇ ℝ, (∀ x, 0 ≤ ℓ x) ∧
      limsup (fun j => ∫ w, |d j w - ℓ (w.2,u j w,B j w.1)| ∂(p j).prod dt₁) atTop +
        (∫ w, |D w - ℓ (w.2,U w,b w.1)| ∂P.prod dt₁) ≤ 1 / (n:ℝ) := by
  obtain ⟨ℓ,hℓ,h⟩ := fluxlimit_eventually G F (e := 1/(n:ℝ)) (by positivity)
  exact ⟨ℓ,hℓ,limsup_with_terminal (fun _ => integral_nonneg fun _ => abs_nonneg _) h⟩

end LSV.RateApprox
