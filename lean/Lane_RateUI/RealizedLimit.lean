module

public import Lane_RateUI.Observation

@[expose] public section

/-! §7 integration of the actual predictable coefficients. The stochastic inputs
are the two grid martingales, the allowed jumps, atom masses and base law;
no input is a UI hypothesis or a convergence assumption. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.BernsteinGrid

open scoped Classical

variable {Z : Type*} [MeasurableSpace Z] {Ω : Type*} {m : MeasurableSpace Ω}
  {κ : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  {R : Reference} {n : ℕ}

abbrev Grid (R : Reference) (n : ℕ) (κ : Type*) [Fintype κ] [MeasurableSpace κ] :=
  Blocks R (degree n) κ (Fin ((n+1)^2))

/-- A single grid on a probability space, at the paper's degree and label set. -/
structure Chain (G : Grid R n κ) (P : Measure Ω) (ℱ : Filtration I m)
    (X : Ω → SkorokhodD01) (v : Z → ℝ → ℝ) (B : Ω → Z) : Prop where
  labels : ∀ k, (G.segment k).v = Dyadic.labels n
  path : Measurable X
  adapted : ∀ t, Measurable[ℱ t] (fun ω => X ω t)
  history : Dyadic.History ℱ (v ∘ B) n
  sites : ∀ᵐ ω ∂P, ∀ t : I, X ω t ∈ Set.range (fun k : Node (degree n) => site (degree n) k)
  jumps : ∀ᵐ ω ∂P, JumpsLE (1/(degree n:ℝ)) (X ω)
  mass : G.AtomLaw P X (Dyadic.feed (v ∘ B) n)
  mart : Martingale (G.compensated X (Dyadic.feed (v ∘ B) n)) ℱ P
  square : Martingale (fun t ω =>
    (G.compensated X (Dyadic.feed (v ∘ B) n) t ω)^2 -
      clock (G.a X (Dyadic.feed (v ∘ B) n) ω) t) ℱ P

namespace Chain

variable {G : Grid R n κ} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration I m} {X : Ω → SkorokhodD01} {v : Z → ℝ → ℝ} {B : Ω → Z}
  (C : Chain G P ℱ X v B)

include C

omit [MeasurableSpace Z] [MeasurableSingletonClass κ] [IsProbabilityMeasure P] in
lemma pred : IsStronglyPredictable ℱ (Dyadic.feed (v ∘ B) n) :=
  Dyadic.approximate_predictable C.history

omit [MeasurableSpace Z] [MeasurableSingletonClass κ] [IsProbabilityMeasure P] in
lemma site_bounds : ∀ᵐ ω ∂P, ∀ t : I, X ω t ∈ Icc (0:ℝ) 1 := by
  filter_upwards [C.sites] with ω hw
  intro t
  obtain ⟨k,hk⟩ := hw t
  rw [← hk]
  exact (G.block t).site_mem k

omit [MeasurableSpace Z] [MeasurableSingletonClass κ] [IsProbabilityMeasure P] in
lemma mark_mem (t : I) (ω : Ω) :
    Dyadic.feed (v ∘ B) n t ω ∈ Set.range (G.block t).v := by
  rw [Blocks.block, C.labels]
  exact Dyadic.feed_mem _ _ _ _

def dyn : Dynamics P ℱ X :=
  G.dynamics C.path C.adapted C.pred C.site_bounds C.mart C.square

variable {Q : Measure Z} [IsFiniteMeasure Q] (hv : Measurable (Function.uncurry v))
    (hp : ∀ᵐ z ∂Q.prod dt₁, 0 < v z.1 z.2) (hi : ∀ᵐ z ∂Q, Integrable (v z) dt₁)

def observed : Observed G P (stepAt (Dyadic.steps v hv hp hi) n B) (Function.uncurry C.dyn.d) :=
  G.realizations C.path C.adapted C.pred (Dyadic.pull_step v hv hp hi B n) C.mark_mem C.mass

lemma observed_price (t : I) :
    ∀ᵐ ω ∂P, X ω t = (C.observed hv hp hi).price (ω,t) := by
  filter_upwards [C.sites] with ω hw
  change X ω t = site (degree n) (readSite (degree n) (X ω (Dyadic.time t)))
  rw [Dyadic.time_coe]
  exact (decode_mem (c:=fun k : Node (degree n) => site (degree n) k) 0 (hw t)).symm

end Chain

section Limit
variable {W : Type*} [MetricSpace W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W] [CompleteSpace W] {Q₀ : ProbabilityMeasure W}
  {A : ℕ → Type*} [∀ j, MeasurableSpace (A j)]
  {P : (j : ℕ) → Measure (A j)} [∀ j, IsProbabilityMeasure (P j)]
  {ℱ : (j : ℕ) → Filtration I (inferInstance : MeasurableSpace (A j))}
  {X : (j : ℕ) → A j → SkorokhodD01}
  {B : (j : ℕ) → A j → W}
  {J : ℕ → Type*} [∀ j, Fintype (J j)] [∀ j, MeasurableSpace (J j)]
  [∀ j, MeasurableSingletonClass (J j)]
  (R : Reference) {G : ∀ j, Grid R j (J j)}

theorem Reference.limit_of_chain (v : W → ℝ → ℝ) (hv : Measurable (Function.uncurry v))
    (hp : ∀ᵐ z ∂(Q₀ : Measure W).prod dt₁, 0 < v z.1 z.2)
    (hi : ∀ᵐ z ∂(Q₀ : Measure W), Integrable (v z) dt₁)
    (hb : ∀ j, MeasurePreserving (B j) (P j) (Q₀ : Measure W))
    (C : ∀ j, Chain (G j) (P j) (ℱ j) (X j) v (B j)) :
    RateUI (fun j => (C j).dyn) ∧ BracketUI (fun j => (C j).dyn) ∧
    ∃ (ν : ProbabilityMeasure (SkorokhodD01 × W)) (φ : ℕ → ℕ),
      StrictMono φ ∧ ContinuousLimit (fun t => R.q t) Q₀
        (fun k ↦ jointLaw (P (φ k)) (X (φ k)) (B (φ k))) ν :=
  R.limit_of_blocks (fun j => (C j).dyn) (Dyadic.steps v hv hp hi) hb
    (fun j => (C j).observed hv hp hi) (fun j => (C j).jumps)
    (fun j => (C j).observed_price hv hp hi)

end Limit
end LSV.RateControl
