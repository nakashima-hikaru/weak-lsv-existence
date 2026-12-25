module

public import Lane_RateUI.StartStep
public import Lane_RateUI.RealizedLimit
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

/-! Finite-segment interface at the endpoints. The next initialization
looks at the new label and the current node. The rate on (s,b] looks at
the same label and the left limit of the price coordinate. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval
namespace LSV.RateControl
open LSV.Statement LSV.Identification
namespace Input

variable {d r : ℕ} {D : Data d r}

open LSV.GridStop Past LSV.RateControl.Dyadic

variable {N : Factor D} {M : Market D}


open LSV.BernsteinGrid

open LSV.Glue

variable {C : Encoding N M} {n : ℕ}

namespace Feed

variable (V : Feed C)
  {κ : Type*} [Fintype κ] [MeasurableSpace κ] {R : Reference} {G : Grid R n κ}

lemma read_mark (hT : D.T = 1) (hg : ∀ i, (G.segment i).v = labels n)
    {k : ℕ} (hk : k < 2^(n+1)) {t : I}
    (ht : t ∈ Ioc (boundary n k) (boundary n (k+1)))
    {Ω : Type*} (b : Ω → Trail d r) (ω : Ω) :
    G.mark (feed (V.v ∘ b) n) t ω =
      V.label n k ((C.schedule hT n).history k (b ω)) := by
  apply labels_injective n
  rw [V.actual_pred hT hk ht]
  have hr : feed V.v n t (b ω) ∈ Set.range (G.block t).v := by
    rw [Blocks.block,hg]
    exact feed_mem _ _ _ _
  exact (congrFun (hg (G.pick t)) _).symm.trans (decode_mem (G.block t).i₀ hr)

lemma read_initial (hT : D.T = 1) (hg : ∀ i, (G.segment i).v = labels n)
    {Ω : Type*} (b : Ω → Trail d r) (ω : Ω) :
    G.mark (feed (V.v ∘ b) n) 0 ω =
      V.label n 0 ((C.schedule hT n).history 0 (b ω)) := by
  have hk : 0 < (2:ℕ)^(n+1) := by positivity
  apply labels_injective n
  rw [V.actual hT hk,Dyadic.label]
  have hr : feed V.v n 0 (b ω) ∈ Set.range (G.block 0).v := by
    rw [Blocks.block,hg]
    exact feed_mem _ _ _ _
  refine (congrFun (hg (G.pick 0)) _).symm.trans ((decode_mem (G.block 0).i₀ hr).trans ?_)
  unfold feed approximate
  rw [Finset.sum_eq_zero,add_zero]
  intro i _
  have hn : ((0:I):ℝ) ∉ cell₁ n i :=
    fun h => not_lt_of_ge (mul_nonneg (Nat.cast_nonneg i)
      (LSV.Lag.mesh_pos zero_lt_one _).le) h.1
  rw [ite_eq_right hn]

end Feed

section Policy

variable {H S ι : Type*} [MeasurableSpace H] [MeasurableSpace S] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [Fintype ι] [StandardBorelSpace S] [Nonempty S]
  (p : Policy (Trail d r) (Trail d r) H S ι) {hT : D.T = 1}

lemma policy_base (he : p.schedule = C.schedule hT n) :
    MeasurePreserving Prod.fst p.full (C.Q : Measure (Trail d r)) := by
  have h : p.schedule.base = C.Q := by rw [he];rfl
  rw [←h]
  exact p.run_base _

lemma policy_at_grid {X : Space (Trail d r) H S → SkorokhodD01}
    (he : p.schedule = C.schedule hT n) (hx : Measurable X)
    (ha : ∀ k ≤ 2^(n+1), ∀ t ≤ boundary n k,
      Measurable[p.past k] (fun w => X w t)) :
    (hist d r).atGrid C.Q (jointLaw p.full X Prod.fst) n := by
  have h : p.schedule.base = C.Q := by rw [he];rfl
  rw [←h]
  exact (hist d r).policy_grid p hx (by rw [he];rfl) (fun _ _ => by rw [he];rfl) ha

omit [MeasurableSingletonClass ι] [Fintype ι] [StandardBorelSpace S] [Nonempty S] in
lemma policy_history (V : Feed C)
    {ℱ : Filtration I (inferInstance : MeasurableSpace (Space (Trail d r) H S))}
    (he : p.schedule = C.schedule hT n)
    (h : ∀ k ≤ 2^(n+1), p.past k ≤ ℱ (boundary n k)) :
    History ℱ (V.v ∘ Prod.fst) n := by
  apply V.history
  intro k hk
  have h1 : Measurable[p.past k] (p.schedule.history k ∘
      (Prod.fst : Space (Trail d r) H S → _)) :=
    measurable_fst.comp (comap_measurable (p.observed k))
  rw [he] at h1
  exact h1.mono (h k hk) le_rfl

end Policy
end Input
end LSV.RateControl
