/-
§8 sqrtApprox. We state the tested formulas also without notation:
the state coordinate is evaluated under each law separately, the
only common object is the bounded continuous nonnegative test.
-/
module

public import Lane_Rigidity.RateApprox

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

theorem sqrtApprox_eventually (G : Grid R S p B u d g) (F : Terminal R S P b U D g)
    (he : 0 < e) :
    ∃ ℓ : (ℝ × ℝ × Z) →ᵇ ℝ, (∀ x, 0 ≤ ℓ x) ∧
      ∀ᶠ j in atTop,
        (∫ w, |d j w - ℓ (w.2,u j w,B j w.1)| ∂(p j).prod dt₁) +
        (∫ w, |D w - ℓ (w.2,U w,b w.1)| ∂P.prod dt₁) ≤ e ∧
        (∫ w, (Real.sqrt ((1-u j w+(G.n j:ℝ)⁻¹)*d j w) -
          Real.sqrt (max (1-u j w) 0 * ℓ (w.2,u j w,B j w.1)))^2 ∂(p j).prod dt₁) +
        (∫ w, (Real.sqrt ((1-U w)*D w) -
          Real.sqrt (max (1-U w) 0 * ℓ (w.2,U w,b w.1)))^2 ∂P.prod dt₁) ≤ e := by
  obtain ⟨ℓ,hℓ,h⟩ := rate_approx G F he
  exact ⟨ℓ,hℓ,h.mono fun _ hj => ⟨hj.1,hj.2.2⟩⟩

/-- Simultaneous (fluxlimit), variance approximation and (sqrtApprox). -/
theorem rates_limsup (G : Grid R S p B u d g) (F : Terminal R S P b U D g)
    (he : 0 < e) :
    ∃ ℓ : (ℝ × ℝ × Z) →ᵇ ℝ, (∀ x, 0 ≤ ℓ x) ∧
      limsup (fun j => lossAt (p j) (d j) (u j) (B j) ℓ) atTop + lossAt P D U b ℓ ≤ e ∧
      limsup (gridVar p d u B ℓ G.n) atTop + finalVar P D U b ℓ ≤ e ∧
      limsup (gridRoot p d u B ℓ G.n) atTop + finalRoot P D U b ℓ ≤ e := by
  obtain ⟨ℓ,hℓ,h⟩ := rate_approx G F he
  refine ⟨ℓ,hℓ,limsup_with_terminal ?_ (h.mono fun _ hj => hj.1),
    limsup_with_terminal ?_ (h.mono fun _ hj => hj.2.1),
    limsup_with_terminal ?_ (h.mono fun _ hj => hj.2.2)⟩
  · exact fun _ => integral_nonneg fun _ => abs_nonneg _
  · exact fun _ => integral_nonneg fun _ => abs_nonneg _
  · exact fun _ => integral_nonneg fun _ => sq_nonneg _

/-- Equation (sqrtApprox), still paired with (fluxlimit). -/
theorem sqrtApprox (G : Grid R S p B u d g) (F : Terminal R S P b U D g)
    (n : ℕ) (hn : 0 < n) :
    ∃ ℓ : (ℝ × ℝ × Z) →ᵇ ℝ, (∀ x, 0 ≤ ℓ x) ∧
      limsup (fun j => ∫ w, |d j w - ℓ (w.2,u j w,B j w.1)| ∂(p j).prod dt₁) atTop +
        (∫ w, |D w - ℓ (w.2,U w,b w.1)| ∂P.prod dt₁) ≤ 1 / (n:ℝ) ∧
      limsup (fun j => ∫ w, |Real.sqrt ((1-u j w+(G.n j:ℝ)⁻¹)*d j w) -
        Real.sqrt (max (1-u j w) 0 * ℓ (w.2,u j w,B j w.1))|^2 ∂(p j).prod dt₁) atTop +
      (∫ w, |Real.sqrt ((1-U w)*D w) -
        Real.sqrt (max (1-U w) 0 * ℓ (w.2,U w,b w.1))|^2 ∂P.prod dt₁) ≤ 1 / (n:ℝ) := by
  obtain ⟨ℓ,hℓ,hd,_,hs⟩ := rates_limsup G F (e := 1 / (n:ℝ)) (by positivity)
  refine ⟨ℓ,hℓ,hd,?_⟩
  simp only [sq_abs]
  exact hs

end LSV.RateApprox
