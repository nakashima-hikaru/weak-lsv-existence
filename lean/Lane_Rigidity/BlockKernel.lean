/-
§8: a Borel kernel for every finite grid. It uses only the
deterministic split solution, and not yet a Skorokhod realization.
-/
module

public import Lane_Rigidity.CellSpread
public import Lane_RateUI.Observed

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.GridKernel
open Young BernsteinGrid RigidityGrid RateControl

variable {κ ι : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  [Fintype ι] {N : ℕ} {R : Reference}
  (G : Blocks R N κ ι) {t : ℝ}

def label (t : ℝ) (i : ι) : V := ⟨(G.block t).v i, (G.block t).hv i⟩

def massAt (t : ℝ) (k : Node N) (i : ι) : ℝ :=
  (G.block t).n (max (G.block t).s (min (G.block t).b t)) k i / Q R.q N t k

def splitRow (t : ℝ) (k : Node N) : Measure V :=
  atomLaw (label G t) (massAt G t k)

theorem label_meas (i : ι) : Measurable (fun t => label G t i) := by
  have h : Measurable (fun j => (G.segment j).v i) := measurable_of_countable _
  exact (h.comp G.measurable).subtype_mk

theorem massAt_meas (k : Node N) (i : ι) : Measurable (fun t => massAt G t k i) := by
  refine Measurable.div ?_ (R.Q_meas k)
  refine Blocks.eval_meas (f := fun j s =>
    (G.segment j).n (max (G.segment j).s (min (G.segment j).b s)) k i) ?_ G.measurable
  intro j
  let B := G.segment j
  have hc : Continuous (fun s : ℝ => max B.s (min B.b s)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hd := (Split.ac_cell B.solution.ac k i).continuousOn.mono Icc_subset_uIcc
  exact (hd.comp_continuous hc
    (fun s => ⟨le_max_left _ _,max_le B.le (min_le_left _ _)⟩)).measurable

theorem splitRow_meas (k : Node N) : Measurable (fun t => splitRow G t k) :=
  atom_meas (label_meas G) (massAt_meas G k)

omit [MeasurableSingletonClass κ] in
theorem massAt_eq (ht : t ∈ Icc (0:ℝ) 1) (k : Node N) (i : ι) :
    massAt G t k i = (G.block t).n t k i / Q R.q N t k := by
  have h := G.covers t ht
  rw [massAt,min_eq_right h.2,max_eq_right h.1]

omit [MeasurableSingletonClass κ] in
theorem massAt_nn (ht : t ∈ Icc (0:ℝ) 1) (k : Node N) (i : ι) :
    0 ≤ massAt G t k i := by
  rw [massAt_eq G ht]
  exact div_nonneg ((G.block t).solution.nonneg t (G.covers t ht) k i) (R.Q_pos ht k).le

omit [MeasurableSingletonClass κ] in
theorem massAt_sum (ht : t ∈ Icc (0:ℝ) 1) (k : Node N) :
    ∑ i, massAt G t k i = 1 := by
  simp_rw [massAt_eq G ht]
  rw [← Finset.sum_div,G.columns ht,div_self (R.Q_pos ht k).ne']

omit [MeasurableSingletonClass κ] in
theorem splitRow_prob (ht : t ∈ Icc (0:ℝ) 1) (k : Node N) :
    IsProbabilityMeasure (splitRow G t k) :=
  atom_prob _ (massAt_nn G ht k) (massAt_sum G ht k)

def row : Kernel ST V :=
  ⟨spreadLaw (splitRow G),spread_meas _ (splitRow_meas G)⟩

instance row_markov : IsMarkovKernel (row G) := by
  constructor
  intro x
  change IsProbabilityMeasure (spreadLaw (splitRow G) x)
  by_cases h : ∃ k : Node N, x ∈ gridSet k
  · obtain ⟨k,hk⟩ := h
    rw [spread_on _ hk]
    exact splitRow_prob G hk.1 k
  · rw [spread_off _ h,unitRow]
    infer_instance

theorem row_on {x : ST} {k : Node N} (hk : x ∈ gridSet k) :
    row G x = splitRow G x.1 k := spread_on _ hk

theorem row_off {x : ST} (hx : ¬ ∃ k : Node N, x ∈ gridSet k) :
    row G x = unitRow := spread_off _ hx

theorem row_site (hN : 0 < N) (ht : t ∈ Icc (0:ℝ) 1) (k : Node N) :
    row G (t,site N k) = splitRow G t k := row_on G (spread_site hN ht k)

theorem row_cellwise (hN : 0 < N) (f : Measure V → ℝ) :
    Cellwise N (fun x => f (row G x)) := spread_cells hN _ f

end LSV.GridKernel
