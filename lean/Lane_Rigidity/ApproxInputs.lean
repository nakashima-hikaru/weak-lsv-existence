/-
§8 source interfaces for approximating the two drifts by the same
bounded continuous test.  Ωⱼ may vary. The reference and limiting
coefficient functions are defined on the whole time--state space.
-/
module

public import Lane_Rigidity.DriftEstimate
public import Lane_RateUI.RateLimit

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology BoundedContinuousFunction unitInterval

namespace LSV.RateApprox
open RateControl Young BernsteinGrid RigidityGrid GridStop

variable {Z : Type*} [MeasurableSpace Z] {Q : Measure Z}

/-- Read a test on the time--state projection. -/
def atState {E : Type*} (U : E × ℝ → ℝ) (g : ST → ℝ) (p : E × ℝ) : ℝ := g (p.2,U p)

/-- Read the limiting base factor on the actual product. -/
def factorAt {E : Type*} (S : Steps Q) (B : E → Z) (p : E × ℝ) : ℝ := S.v (B p.1) p.2

theorem atState_meas {E : Type*} [MeasurableSpace E] {U : E × ℝ → ℝ} {g : ST → ℝ}
    (hU : Measurable U) (hg : Measurable g) : Measurable (atState U g) :=
  hg.comp (measurable_snd.prodMk hU)

theorem factorAt_meas {E : Type*} [MeasurableSpace E] (S : Steps Q)
    {B : E → Z} (hB : Measurable B) : Measurable (factorAt S B) :=
  S.measurable_v.comp ((hB.comp measurable_fst).prodMk measurable_snd)

/-- Fields are the prelimit identities, (meanlimit) and the weak
forward equation. No denominator or drift approximation is included. -/
structure Grid (R : Reference) (S : Steps Q)
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    (p : (j : ℕ) → Measure (Ω j)) (B : (j : ℕ) → Ω j → Z)
    (u d : (j : ℕ) → Ω j × ℝ → ℝ) (g : ST → ℝ) where
  n : ℕ → ℕ
  A : (j : ℕ) → Ω j × ℝ → ℝ
  m : ℕ → ST → ℝ
  fp : WeakFP 1 R.q R.L
  pos : ∀ j, 0 < n j
  grows : Tendsto n atTop atTop
  base : ∀ j, MeasurePreserving (B j) (p j) Q
  rows : ∀ j, R.Rows (p j) (n j) (u j) (A j)
  state : ∀ j, Measurable (u j)
  meas : ∀ j, Measurable (m j)
  cells : ∀ j, Cellwise (n j) (m j)
  means : ∀ j, Means ((p j).prod dt₁) (stepAt S j (B j)) (d j) (A j) (atState (u j) (m j))
  dmeas : ∀ j, Measurable (d j)
  dint : ∀ j, Integrable (d j) ((p j).prod dt₁)
  dnn : ∀ j, ∀ᵐ w ∂(p j).prod dt₁, 0 ≤ d j w
  ui : RefUI p d
  conv : TendstoInMeasure (refFlux R) m atTop g

/-- The limiting law as needed by the approximation argument. -/
structure Terminal (R : Reference) (S : Steps Q)
    {E : Type*} [MeasurableSpace E] (P : Measure E) (b : E → Z) (U D : E × ℝ → ℝ)
    (g : ST → ℝ) : Prop where
  base : MeasurePreserving b P Q
  state : Measurable U
  price : (P.prod dt₁).map (fun w => (w.2,U w)) = R.law
  meas : Measurable g
  drift : Law (P.prod dt₁) (factorAt S b) D (atState U (active R)) (atState U g)

variable {R : Reference} {S : Steps Q}
  {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
  {p : (j : ℕ) → Measure (Ω j)} [∀ j, IsProbabilityMeasure (p j)]
  {B : (j : ℕ) → Ω j → Z} {u d : (j : ℕ) → Ω j × ℝ → ℝ}
  {g : ST → ℝ}
  {E : Type*} [MeasurableSpace E] {P : Measure E} {b : E → Z} {U D : E × ℝ → ℝ}

theorem Grid.law (G : Grid R S p B u d g) (j : ℕ) :
    Law ((p j).prod dt₁) (stepAt S j (B j)) (d j) (G.A j) (atState (u j) (G.m j)) :=
  law_of_means (G.means j) (step_meas S j (G.base j)) (step_pos S j _)
    (G.dmeas j) (G.dint j) (G.dnn j)

omit [∀ (j : ℕ), IsProbabilityMeasure (p j)] in
theorem Grid.active_int (G : Grid R S p B u d g) (j : ℕ) :
    Integrable (G.A j) ((p j).prod dt₁) := (G.means j).integrable_A

theorem Terminal.active_int (F : Terminal R S P b U D g) :
    Integrable (atState U (active R)) (P.prod dt₁) := by
  have h := RigidityGrid.active_int R
  rw [← F.price] at h
  exact h.comp_measurable (measurable_snd.prodMk F.state)

/-- §7 supplies the uniform integrability input from the genuine
dynamics and the two row identities. -/
def gridOfDynamics [IsFiniteMeasure Q] {n : ℕ → ℕ}
    {A : (j : ℕ) → Ω j × ℝ → ℝ} {m : ℕ → ST → ℝ}
    {ℱ : (j : ℕ) → Filtration I (inferInstance : MeasurableSpace (Ω j))}
    {X : (j : ℕ) → Ω j → SkorokhodD01}
    (Dyn : ∀ j, Dynamics (p j) (ℱ j) (X j))
    (hfp : WeakFP 1 R.q R.L) (hN : ∀ j, 0 < n j) (hn : Tendsto n atTop atTop)
    (hb : ∀ j, MeasurePreserving (B j) (p j) Q)
    (hr : ∀ j, R.Rows (p j) (n j) (u j) (A j)) (hu : ∀ j, Measurable (u j))
    (hm : ∀ j, Measurable (m j)) (hc : ∀ j, Cellwise (n j) (m j))
    (he : ∀ j, Means ((p j).prod dt₁) (stepAt S j (B j)) (Function.uncurry (Dyn j).d)
      (A j) (atState (u j) (m j)))
    (hl : TendstoInMeasure (refFlux R) m atTop g) :
    Grid R S p B u (fun j => Function.uncurry (Dyn j).d) g :=
  ⟨n,A,m,hfp,hN,hn,hb,hr,hu,hm,hc,he,fun j => (Dyn j).measurable_d,
    fun j => (Dyn j).integrable_d,
    fun j => Eventually.of_forall fun x => (Dyn j).nonnegative x.1 x.2,
    ui_of_rateUI Dyn (R.rates Dyn S hb hN hr he).1,hl⟩

/-- Recover the full limiting interface from the law of the positive
label and the weighted row identity proved in (meanlimit). -/
theorem terminalOfRows
    {r π : Kernel ST V} [IsMarkovKernel r] [IsMarkovKernel π]
    {v : E × ℝ → V} (hb : MeasurePreserving b P Q) (hU : Measurable U)
    (hv : Measurable v) (hve : (fun w => (v w).val) =ᵐ[P.prod dt₁] factorAt S b)
    (hocc : (P.prod dt₁).map (fun w => ((w.2,U w),v w)) = R.law ⊗ₘ r)
    (hj : (R.law ⊗ₘ r).withDensity
      (fun x => ENNReal.ofReal (rowRate (active R) r x)) = refFlux R ⊗ₘ π) :
    Terminal R S P b U
      (fun w => rowRate (active R) r ((w.2,U w),v w)) (meanVersion (active R) r) := by
  have hm : Measurable (fun w => (w.2,U w)) := measurable_snd.prodMk hU
  obtain ⟨hi,_⟩ := rowRate_realization (active_meas R) (active_nonneg R) hj hm hv hocc
  have hp : (P.prod dt₁).map (fun w => (w.2,U w)) = R.law := by
    have h := congrArg Measure.fst hocc
    rw [Measure.fst_compProd, Measure.fst, Measure.map_map measurable_fst (hm.prodMk hv)] at h
    exact h
  have hg := meanVersion_measurable (active_meas R) r
  refine ⟨hb,hU,hp,hg,atState_meas hU (active_meas R),atState_meas hU hg,
    factorAt_meas S hb.measurable,(rowRate_measurable (active_meas R) r).comp (hm.prodMk hv),hi,?_⟩
  filter_upwards [hve] with w hw
  refine ⟨active_nonneg R _,meanVersion_pos _ _ _,(v w).property.le.trans hw.le,?_⟩
  change active R (w.2,U w) * (v w).val / meanVersion (active R) r (w.2,U w) =
    active R (w.2,U w) / meanVersion (active R) r (w.2,U w) * factorAt S b w
  rw [← hw,mul_div_right_comm]

end LSV.RateApprox
