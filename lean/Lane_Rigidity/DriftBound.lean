/-
§8 driftApproxBound under both laws. The price estimate is
one-sided; no convergence of the unweighted node densities is used.
-/
module

public import Lane_Rigidity.PacketLimits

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

def Grid.cost (G : Grid R S p B u d g) (T : Packet Z δ K) (j : ℕ) :=
  budget δ K ‖T.k‖
    (∫ w, G.A j w * |clippedInv δ (G.m j (w.2,u j w)) - T.b (w.2,u j w)| ∂(p j).prod dt₁)
    (∫ z, R.loss T.k (G.n j) z ∂R.law) (truncGap S K j + T.factorError S)

def Grid.cut_loss (G : Grid R S p B u d g) (T : Packet Z δ K) (j : ℕ) :=
  cutLoss (p j) (stepAt S j (B j)) (G.A j) (atState (u j) (G.m j)) (u j) (B j) T

omit [SecondCountableTopology Z] in
omit [BorelSpace Z] in
theorem Grid.cost_tendsto (G : Grid R S p B u d g) (T : Packet Z δ K)
    (hδ : 0 < δ) (hK : 0 < K) :
    Tendsto (G.cost T) atTop (𝓝 (T.bound R S g)) := by
  have hx := denomApprox G.fp G.pos G.grows G.rows G.state G.active_int
    hδ G.meas G.cells G.conv T.b.continuous T.hb
  have hy := T.price_convergence R G.pos G.grows
  have hz : Tendsto (fun j => truncGap S K j + T.factorError S) atTop (𝓝 (T.factorError S)) := by
    simpa only [zero_add,truncGap] using (trunc_step_L1 S hK).add_const (T.factorError S)
  exact ((hx.const_mul K).add (hy.const_mul (K/δ))).add (hz.const_mul (‖T.k‖/δ))

omit [SecondCountableTopology Z] in
theorem Grid.cut_upper (G : Grid R S p B u d g) (T : Packet Z δ K)
    (hδ : 0 < δ) (hK : 0 < K) (j : ℕ) :
    G.cut_loss T j ≤ G.cost T j :=
  (cutLoss_bound T hδ hK (G.law j) (G.active_int j) (G.state j) (G.base j).measurable).trans
    (budget_mono hδ hK (norm_nonneg _) le_rfl
      (R.transfer_bound (G.pos j) (G.rows j) (G.state j) (G.active_int j) T.k)
      (T.factor_upper S j hK (G.base j)))

omit [SecondCountableTopology Z] in
/-- Equation (driftApproxBound). -/
theorem driftApproxBound (G : Grid R S p B u d g) (T : Packet Z δ K)
    (hδ : 0 < δ) (hK : 0 < K) :
    limsup (G.cut_loss T) atTop ≤ T.bound R S g := by
  have hc := G.cost_tendsto T hδ hK
  refine (limsup_le_limsup (Eventually.of_forall (G.cut_upper T hδ hK))
    ?_ hc.isBoundedUnder_le).trans hc.limsup_eq.le
  exact isCoboundedUnder_le_of_le _ (fun _ => integral_nonneg fun _ => abs_nonneg _)

omit [SecondCountableTopology Z] in
/-- Same right hand side for the limiting law. -/
theorem Terminal.cut_upper (F : Terminal R S P b U D g) (T : Packet Z δ K)
    (hδ : 0 < δ) (hK : 0 < K) :
    cutLoss P (factorAt S b) (atState U (active R)) (atState U g) U b T ≤ T.bound R S g :=
  (cutLoss_bound T hδ hK F.drift F.active_int F.state F.base.measurable).trans
    (budget_mono hδ hK (norm_nonneg _)
      (denomApprox_limit F.state F.price hδ F.meas T.b.continuous.measurable).le
      (T.price_pull F.state F.price).le (T.factor_pull S hK F.base).le)

end LSV.RateApprox
