/-
§8. Simultaneous approximation of the drift, predictable quadratic
variation rate, and its square root by the same continuous test.
-/
module

public import Lane_Rigidity.FluxLimit
public import Lane_Rigidity.PriceBounds
public import Lane_Rigidity.RootBound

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

def gridVar (p : ∀ j, Measure (Ω j))
    (d u : (j : ℕ) → Ω j × ℝ → ℝ) (B : (j : ℕ) → Ω j → Z)
    (ℓ : (ℝ × ℝ × Z) →ᵇ ℝ) (n : ℕ → ℕ) (j : ℕ) :=
  bracketError ((p j).prod dt₁) (u j) (d j) (readAt ℓ (u j) (B j)) (n j:ℝ)⁻¹

def gridRoot (p : ∀ j, Measure (Ω j))
    (d u : (j : ℕ) → Ω j × ℝ → ℝ) (B : (j : ℕ) → Ω j → Z)
    (ℓ : (ℝ × ℝ × Z) →ᵇ ℝ) (n : ℕ → ℕ) (j : ℕ) :=
  rootError ((p j).prod dt₁) (u j) (d j) (readAt ℓ (u j) (B j)) (n j:ℝ)⁻¹

def finalVar (P : Measure E) (D U : E × ℝ → ℝ) (b : E → Z) (ℓ : (ℝ × ℝ × Z) →ᵇ ℝ) :=
  ∫ w, |(1-U w)*D w - max (1-U w) 0*readAt ℓ U b w| ∂P.prod dt₁

def finalRoot (P : Measure E) (D U : E × ℝ → ℝ) (b : E → Z) (ℓ : (ℝ × ℝ × Z) →ᵇ ℝ) :=
  ∫ w, (Real.sqrt ((1-U w)*D w) - Real.sqrt (max (1-U w) 0*readAt ℓ U b w))^2 ∂P.prod dt₁

omit [IsFiniteMeasure Q] in
theorem Terminal.errors (F : Terminal R S P b U D g)
    (ℓ : (ℝ × ℝ × Z) →ᵇ ℝ) (hℓ : ∀ x, 0 ≤ ℓ x) :
    finalRoot P D U b ℓ ≤ finalVar P D U b ℓ ∧
    finalVar P D U b ℓ ≤ lossAt P D U b ℓ := by
  have h := variance_to_drift F.state F.drift.md (readAt_meas ℓ F.state F.base.measurable)
    F.drift.idrift (readAt_int ℓ F.state F.base.measurable) (h := 0)
    le_rfl F.support F.drift.nonneg (fun _ => hℓ _)
  simpa only [rootError,bracketError,add_zero,zero_mul,finalRoot,finalVar,lossAt] using h

omit [IsFiniteMeasure Q] in
theorem Grid.errors (G : Grid R S p B u d g)
    (ℓ : (ℝ × ℝ × Z) →ᵇ ℝ) (hℓ : ∀ x, 0 ≤ ℓ x) (j : ℕ) :
    gridRoot p d u B ℓ G.n j ≤ gridVar p d u B ℓ G.n j ∧
    gridVar p d u B ℓ G.n j ≤
      lossAt (p j) (d j) (u j) (B j) ℓ + (G.n j:ℝ)⁻¹ * ∫ w, d j w ∂(p j).prod dt₁ :=
  variance_to_drift (G.state j) (G.dmeas j) (readAt_meas ℓ (G.state j) (G.base j).measurable)
    (G.dint j) (readAt_int ℓ (G.state j) (G.base j).measurable)
    (inv_nonneg.mpr (Nat.cast_nonneg _)) (G.support j) (G.dnn j) (fun _ => hℓ _)

/-- All three estimates hold simultaneously for large j. -/
theorem rate_approx (G : Grid R S p B u d g) (F : Terminal R S P b U D g)
    (he : 0 < e) :
    ∃ ℓ : (ℝ × ℝ × Z) →ᵇ ℝ, (∀ x, 0 ≤ ℓ x) ∧
      ∀ᶠ j in atTop, lossAt (p j) (d j) (u j) (B j) ℓ + lossAt P D U b ℓ ≤ e ∧
        gridVar p d u B ℓ G.n j + finalVar P D U b ℓ ≤ e ∧
        gridRoot p d u B ℓ G.n j + finalRoot P D U b ℓ ≤ e := by
  obtain ⟨ℓ,hℓ,h⟩ := fluxlimit_at G F (half_pos he)
  obtain ⟨ht,hu⟩ := F.errors ℓ hℓ
  refine ⟨ℓ,hℓ,?_⟩
  filter_upwards [h,G.mesh_mass.eventually_lt_const (half_pos he)] with j hj hmesh
  obtain ⟨hk,hl⟩ := G.errors ℓ hℓ j
  have hh : gridVar p d u B ℓ G.n j + finalVar P D U b ℓ ≤ e := by
    exact (add_le_add hl hu).trans (by rw [add_right_comm]; linarith only [hj,hmesh])
  exact ⟨hj.trans (half_le_self he.le),hh,(add_le_add hk ht).trans hh⟩

end LSV.RateApprox
