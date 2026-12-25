module

public import Lane_RateUI.BranchLaw

@[expose] public section

/-! The prescribed forward mass on one segment of the *final* law,
including both endpoints. The integration over auxiliary Brownian fill
is exactly the cloud marginal of the quantile-coupled family. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl

open LSV.Glue LSV.BernsteinGrid LSV.BernsteinGrid.Block
namespace Branch

variable {Z E H ι : Type*} [MeasurableSpace Z] [MeasurableSpace E] [MeasurableSpace H]
  [MeasurableSpace ι] [Fintype ι] [MeasurableSingletonClass ι] {N : ℕ}
  (p : Policy Z E H (Segment N) (Node N × ι))
  {j : ℕ} {B : Block ι N} {κ : ℝ} {hκ : 0 < κ}

def arrives (k₀ : Node N) (t : ℝ) (k : Node N) : Set (Segment N) :=
  {x | atNode k₀ x.1 t = k}

lemma arrives_meas (k₀ : Node N) (t : ℝ) (k : Node N) :
    MeasurableSet (arrives k₀ t k) :=
  ((atNode_meas k₀).comp (measurable_fst.prodMk (measurable_const (a:=t))))
    (measurableSet_singleton k)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma arrival_law {i : ι} (k₀ : Node N) (t : ℝ) (k : Node N) :
    (B.rows hκ (k₀,i) : Measure (ℝ × Segment N)).real
        (Prod.snd ⁻¹' arrives k₀ t k) =
      (B.law i).real {ω | atNode k₀ ω t = k} := by
  have hm : MeasurableSet {ω | atNode k₀ ω t = k} :=
    ((atNode_meas k₀).comp (measurable_id'.prodMk (measurable_const (a:=t))))
      (measurableSet_singleton k)
  exact congrArg ENNReal.toReal
    ((B.cloud_law i k₀ hκ).measure_preimage hm.nullMeasurableSet)

theorem transition (hj : j < p.schedule.steps) (hr : p.family j = B.rows hκ)
    (hm : ∀ k i, p.full.real {ω | p.row j ω = (k,i)} = B.m k i)
    {t : ℝ} (ht : t ∈ Icc B.s B.b) (k : Node N) (i : ι) :
    p.full.real {ω | atNode (p.row j ω).1 (ω.2.2 j).1 t = k ∧ (p.row j ω).2 = i}
      = B.n t k i := by
  let A (l : Node N) : Set (Space Z H (Segment N)) :=
    {ω | p.row j ω = (l,i)} ∩ {ω | ω.2.2 j ∈ arrives l t k}
  have ha (l) : MeasurableSet (A l) := ((row_meas p j)
    (measurableSet_singleton (l,i))).inter (selected_meas j (arrives_meas l t k))
  have hd : Pairwise (fun u v => Disjoint (A u) (A v)) := by
    intro u v huv
    apply Set.disjoint_left.mpr
    intro ω hu hv
    exact huv (congrArg Prod.fst ((show p.row j ω = (u,i) from hu.1).symm.trans hv.1))
  have he : {ω | atNode (p.row j ω).1 (ω.2.2 j).1 t = k ∧ (p.row j ω).2 = i} =
      ⋃ l, A l := by
    ext ω
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨(p.row j ω).1,Prod.ext rfl h.2,h.1⟩
    · intro h
      obtain ⟨l,h₁,h₂⟩ := Set.mem_iUnion.mp h
      change p.row j ω = (l,i) at h₁
      simp only [mem_ofPred_eq,h₁,and_true]
      exact h₂
  rw [he,measureReal_iUnion_fintype hd ha,←B.mass_law i ht k]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold A
  rw [event p hj (l,i) (arrives_meas l t k),hr,hm,arrival_law]

end Branch
end LSV.RateControl
