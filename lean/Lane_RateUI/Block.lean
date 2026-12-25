module

public import Lane_RateUI.Conditional

@[expose] public section

/-!
# Exact finite-segment realization of the two row means
We use the masses of the finite pair, not a hypothesis about a conditional law.
The selector can choose either segment at a shared endpoint, provided the same
choice is used for the observed label. The time-integrated rates do not see the
choice of left/right endpoint representative.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.BernsteinGrid

variable {κ ι : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  [Fintype ι] {N : ℕ} {R : Reference}

def blockMean (B : Block ι N) (t : ℝ) (k : Node N) :=
  Split.weight B.v (B.n (max B.s (min B.b t)) k) / Q B.q N t k

omit [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] in
lemma blockMean_eq {B : Block ι N} {t : ℝ} (ht : t ∈ Icc B.s B.b) (k : Node N) :
    blockMean B t k = B.vmean t k := by
  rw [blockMean,min_eq_right ht.2,max_eq_right ht.1]
  rfl

omit [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] in
lemma blockMean_meas (B : Block ι N) (h : B.q = R.q) (k : Node N) :
    Measurable fun t => blockMean B t k := by
  have hc : Continuous (fun t : ℝ => max B.s (min B.b t)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hg := (B.weight_cont k).comp_continuous hc
    (fun t => ⟨le_max_left _ _,max_le B.le (min_le_left _ _)⟩)
  unfold blockMean
  rw [h]
  exact hg.measurable.div (R.Q_meas k)

structure Blocks (R : Reference) (N : ℕ)
    (κ ι : Type*) [Fintype κ] [MeasurableSpace κ] [Fintype ι] where
  segment : κ → Block ι N
  price : ∀ j, (segment j).q = R.q
  flux : ∀ j, (segment j).L = R.L
  pick : ℝ → κ
  measurable : Measurable pick
  covers : ∀ t ∈ Icc (0:ℝ) 1, t ∈ Icc (segment (pick t)).s (segment (pick t)).b

namespace Blocks

variable (G : Blocks R N κ ι)

abbrev block (t : ℝ) : Block ι N := G.segment (G.pick t)
abbrev mean (t : ℝ) (k : Node N) := blockMean (G.block t) t k

lemma eval_meas {f : κ → ℝ → ℝ} (hf : ∀ j, Measurable (f j)) {p : ℝ → κ}
    (hp : Measurable p) : Measurable (fun t => f (p t) t) :=
  (measurable_from_prod_countable_left (f:=fun z : ℝ × κ => f z.2 z.1) hf).comp
      (measurable_id.prodMk hp)

lemma mean_meas (k : Node N) : Measurable (fun t => G.mean t k) := by
  unfold mean block
  exact eval_meas (f:=fun j t => blockMean (G.segment j) t k)
    (fun j => blockMean_meas (R:=R) (G.segment j) (G.price j) k) G.measurable

omit [MeasurableSingletonClass κ] in
lemma mean_pos {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (k : Node N) :
    0 < G.mean t k := by
  rw [mean,blockMean_eq (G.covers t ht)]
  exact (G.block t).vmean_pos (G.covers t ht) k

omit [MeasurableSingletonClass κ] in
lemma columns {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (k : Node N) :
    ∑ i, (G.block t).n t k i = Q R.q N t k := by
  rw [(G.block t).solution.columns t (G.covers t ht)]
  exact congrArg (fun q => Q q N t k) (G.price (G.pick t))

omit [MeasurableSingletonClass κ] in
lemma weight {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (k : Node N) :
    ∑ i, (G.block t).v i * (G.block t).n t k i = Q R.q N t k * G.mean t k := by
  rw [mean,blockMean_eq (G.covers t ht),← (G.block t).vmean_identity (G.covers t ht)]
  rw [show (G.block t).q = R.q from G.price _]

omit [MeasurableSingletonClass κ] in
lemma simultaneous :
    ∀ᵐ t ∂dt₁, t ∈ Icc (0:ℝ) 1 ∧
      (∀ k i, (G.block t).speed k i t = (R.A0 N t k / G.mean t k) * (G.block t).v i) ∧
      (∀ k, ∑ i, (G.block t).n t k i * (G.block t).speed k i t =
        Q R.q N t k * R.A0 N t k) := by
  have h : ∀ᵐ t ∂volume, ∀ j, t ∈ Icc (G.segment j).s (G.segment j).b →
      (∀ k i, (G.segment j).speed k i t = (G.segment j).raw t k i) ∧
      (∀ k, ∑ i, (G.segment j).n t k i * (G.segment j).speed k i t =
        (N:ℝ)⁻¹ * H ((G.segment j).L t) N k) := by
    rw [ae_all_iff]
    intro j
    exact (ae_restrict_iff' measurableSet_Icc).1
      ((G.segment j).simultaneous.and (G.segment j).projection_ae)
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem measurableSet_Ioc] with t he ht
  have h1 := Ioc_subset_Icc_self ht
  have h2 := G.covers t h1
  obtain ⟨hr,hp⟩ := he (G.pick t) h2
  have hq : (G.block t).q = R.q := G.price _
  have hL : (G.block t).L = R.L := G.flux _
  refine ⟨h1, fun k i => ?_, fun k => ?_⟩
  · have htki : (G.block t).speed k i t = (G.block t).raw t k i := hr k i
    rw [htki,mean,blockMean_eq h2,Block.raw,Split.drift,Block.vmean,hL,hq,div_mul_eq_mul_div]
  · rw [R.A0_cancel h1,← hL]
    exact hp k

include G in
omit [MeasurableSingletonClass κ] in
lemma A0_nn : ∀ᵐ t ∂dt₁, ∀ k, 0 ≤ R.A0 N t k := by
  filter_upwards [G.simultaneous] with t ht
  intro k
  apply nonneg_of_mul_nonneg_right _ (R.Q_pos ht.1 k)
  rw [← ht.2.2 k]
  exact Finset.sum_nonneg fun i _ => mul_nonneg
    ((G.block t).solution.nonneg _ (G.covers t ht.1) k i)
    ((G.block t).speed_nonneg k i t)

end Blocks
end LSV.RateControl
