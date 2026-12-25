module

public import Lane_RateUI.Observed
public import Lane_RateUI.RateLimit

@[expose] public section

/-! §7 from the finite pair law to the path-law limit. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.BernsteinGrid

open scoped BoundedContinuousFunction

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z]

section Single
variable {κ ι : Type*} [Fintype κ] [MeasurableSpace κ] [Fintype ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {N : ℕ} {R : Reference}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {v d : Ω × ℝ → ℝ} {G : Blocks R N κ ι}
  {X : Ω → SkorokhodD01} {B : Ω → Z}

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem Observed.nodeLaw (W : Observed G P v d) (hX : Measurable X) (hb : Measurable B)
    (t : I) (he : ∀ᵐ ω ∂P, X ω t = W.price (ω,t)) :
    NodeLaw (R.q t) ((jointLaw P X B).map (fun w ↦ w.1 t)) N := by
  intro f
  have heval : Measurable (fun w : SkorokhodD01 × Z => w.1 t) :=
    (SkorokhodD01.measurable_eval t).comp measurable_fst
  change (∫ x, f x ∂((P.map (fun ω => (X ω, B ω))).map (fun w ↦ w.1 t))) = _
  rw [Measure.map_map heval (hX.prodMk hb),
    integral_map (heval.comp (hX.prodMk hb)).aemeasurable f.continuous.aestronglyMeasurable,
    ← Fin.sum_univ_eq_sum_range]
  change (∫ ω, f (X ω t) ∂P) = _
  refine (integral_congr_ae (g:=fun ω => f (W.price (ω,t)))
    (he.mono (fun _ h => congrArg f h))).trans ?_
  refine (W.marginal_node t.property (fun k => f (site N k))).trans ?_
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end Single

variable [CompleteSpace Z] {Q₀ : ProbabilityMeasure Z}
  {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
  {P : (j : ℕ) → Measure (Ω j)} [∀ j, IsProbabilityMeasure (P j)]
  {ℱ : (j : ℕ) → Filtration I (inferInstance : MeasurableSpace (Ω j))}
  {X : (j : ℕ) → Ω j → SkorokhodD01}
  {B : (j : ℕ) → Ω j → Z}
  {κ ι : ℕ → Type*} [∀ j, Fintype (κ j)] [∀ j, MeasurableSpace (κ j)]
  [∀ j, MeasurableSingletonClass (κ j)] [∀ j, Fintype (ι j)]
  [∀ j, MeasurableSpace (ι j)] [∀ j, MeasurableSingletonClass (ι j)]
  (R : Reference) {G : ∀ j, Blocks R (degree j) (κ j) (ι j)}

/-- Actual sequence of §5 blocks.  Input: observed finite atom masses, martingales
and common base.  Output includes both tail controls and all fixed time laws. -/
theorem Reference.limit_of_blocks
    (D : ∀ j, Dynamics (P j) (ℱ j) (X j)) (S : Steps (Q₀ : Measure Z))
    (hb : ∀ j, MeasurePreserving (B j) (P j) (Q₀ : Measure Z))
    (W : ∀ j, Observed (G j) (P j) (stepAt S j (B j)) (Function.uncurry (D j).d))
    (hj : ∀ j, ∀ᵐ ω ∂P j, JumpsLE (1 / (degree j:ℝ)) (X j ω))
    (hx : ∀ j (t : I), ∀ᵐ ω ∂P j, X j ω t = (W j).price (ω,t)) :
    RateUI D ∧ BracketUI D ∧
    ∃ (ν : ProbabilityMeasure (SkorokhodD01 × Z)) (φ : ℕ → ℕ),
      StrictMono φ ∧ ContinuousLimit (fun t => R.q t) Q₀
        (fun k ↦ jointLaw (P (φ k)) (X (φ k)) (B (φ k))) ν := by
  have hr := fun j => (W j).rows
  have ht := fun j => (W j).means (step_integrable S j (hb j)) (D j).integrable_d
  obtain ⟨hu,ha⟩ := R.rates D S hb degree_pos hr ht
  exact ⟨hu,ha,R.continuous_limit D S hb degree_pos degree_tendsto hr ht hj
    (fun j t => (W j).nodeLaw (D j).paths (hb j).measurable t (hx j t))⟩

end LSV.RateControl
