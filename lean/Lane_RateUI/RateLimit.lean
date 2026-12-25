module

public import Lane_RateUI.Transfer
public import Lane_RateUI.Dyadic
public import LSV.GridContinuousLimit

@[expose] public section

/-! §7: joint continuous extraction with no UI assumption.
The input consists of the grid martingales, exact marginals, the two
row identities, the base law and the shrinking jump bounds. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.BernsteinGrid

namespace Reference

variable {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
  {P : (j : ℕ) → Measure (Ω j)} [∀ j, IsProbabilityMeasure (P j)]
  {ℱ : (j : ℕ) → Filtration I (inferInstance : MeasurableSpace (Ω j))}
  {X : (j : ℕ) → Ω j → SkorokhodD01} {N : ℕ → ℕ}
  {U A m : (j : ℕ) → Ω j × ℝ → ℝ}

section Rates
variable {Z : Type*} [MeasurableSpace Z] {Q₀ : Measure Z}
  {B : (j : ℕ) → Ω j → Z} (R : Reference)

/-- The common weighted mass at every grid index, not merely a bound. -/
theorem mass_identity (D : ∀ j, Dynamics (P j) (ℱ j) (X j)) (S : Steps Q₀)
    (B : (j : ℕ) → Ω j → Z)
    (hN : ∀ j, 0 < N j)
    (hr : ∀ j, R.Rows (P j) (N j) (U j) (A j))
    (h : ∀ j, Means ((P j).prod dt₁) (stepAt S j (B j)) (Function.uncurry (D j).d)
      (A j) (m j)) (j : ℕ) :
    (∫ p, Function.uncurry (D j).d p ∂rateLaw (P j)) = ∫ t, totalRate R.L t ∂dt₁ := by
  exact (gridmass D S B h j).trans (R.mean (hN j) (hr j) (h j).integrable_A)

theorem rates [IsFiniteMeasure Q₀] (D : ∀ j, Dynamics (P j) (ℱ j) (X j)) (S : Steps Q₀)
    (hb : ∀ j, MeasurePreserving (B j) (P j) Q₀)
    (hN : ∀ j, 0 < N j)
    (hr : ∀ j, R.Rows (P j) (N j) (U j) (A j))
    (h : ∀ j, Means ((P j).prod dt₁) (stepAt S j (B j)) (Function.uncurry (D j).d)
      (A j) (m j)) : RateUI D ∧ BracketUI D := by
  have hui := rateUI D S hb h
    (R.refUI hN hr (fun j => (h j).measurable_A) (fun j => (h j).integrable_A))
    (Λ:=∫ t, totalRate R.L t ∂dt₁) (fun j => (R.mass_identity D S B hN hr h j).le)
  exact ⟨hui,bracketUI_of_rateUI D hui⟩

end Rates

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] [CompleteSpace Z]
  {B : (j : ℕ) → Ω j → Z} {Q₀ : ProbabilityMeasure Z} (R : Reference)

theorem continuous_limit
    (D : ∀ j, Dynamics (P j) (ℱ j) (X j)) (S : Steps (Q₀ : Measure Z))
    (hb : ∀ j, MeasurePreserving (B j) (P j) (Q₀ : Measure Z))
    (hN : ∀ j, 0 < N j) (hn : Tendsto N atTop atTop)
    (hr : ∀ j, R.Rows (P j) (N j) (U j) (A j))
    (h : ∀ j, Means ((P j).prod dt₁) (stepAt S j (B j)) (Function.uncurry (D j).d)
      (A j) (m j))
    (hj : ∀ j, ∀ᵐ ω ∂P j, JumpsLE (1 / (N j:ℝ)) (X j ω))
    (hm : ∀ j (t:I), NodeLaw (R.q t)
      ((jointLaw (P j) (X j) (B j)).map (fun w ↦ w.1 t)) (N j)) :
    ∃ (ν : ProbabilityMeasure (SkorokhodD01 × Z)) (φ : ℕ → ℕ),
      StrictMono φ ∧ ContinuousLimit (fun t => R.q t) Q₀
        (fun k ↦ jointLaw (P (φ k)) (X (φ k)) (B (φ k))) ν :=
  pathlimit_marginals D (R.rates D S hb hN hr h).1 (fun j => (hb j).measurable)
    (fun j => (hb j).map_eq) hn hj
    (fun t => (R.support t t.property).mono fun _ hx => Ioo_subset_Icc_self hx) hm

end Reference

/-- j = n + 1, N_j = 2^(2j). -/
def degree (n : ℕ) : ℕ := 2 ^ (2*(n+1))

lemma degree_pos (n : ℕ) : 0 < degree n := by unfold degree; positivity

lemma degree_tendsto : Tendsto degree atTop atTop := by
  apply tendsto_atTop_mono (f:=fun n : ℕ => n) _ tendsto_id
  intro n
  unfold degree
  exact (show n ≤ 2*(n+1) by omega).trans (Nat.lt_two_pow_self).le

end LSV.RateControl
