module

public import Lane_RateUI.Block

@[expose] public section

/-! From exact atom masses to both projection tests.  This step allows
left-node predictable d and current-node v: they are used only up to a
product-null set. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.BernsteinGrid

variable {κ ι : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  [Fintype ι] {N : ℕ} {R : Reference} [MeasurableSpace ι] [MeasurableSingletonClass ι]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {v d : Ω × ℝ → ℝ} {G : Blocks R N κ ι}

/-- What is read off from the forward equations on each segment.
There are no integrals of unbounded tests or conditional means in this input. -/
structure Observed (G : Blocks R N κ ι) (P : Measure Ω) (v d : Ω × ℝ → ℝ) where
  node : Ω × ℝ → Node N
  label : Ω × ℝ → ι
  know : Measurable node
  mark : Measurable label
  atom : ∀ t ∈ Icc (0:ℝ) 1, ∀ k i, P.real {ω | node (ω,t) = k ∧ label (ω,t) = i} =
    (G.block t).n t k i
  step : ∀ᵐ p ∂P.prod dt₁, v p = (G.block p.2).v (label p)
  speed : ∀ᵐ p ∂P.prod dt₁, d p = (G.block p.2).speed (node p) (label p) p.2

namespace Observed
variable (W : Observed G P v d)

def price (p : Ω × ℝ) := site N (W.node p)
def A (p : Ω × ℝ) := R.A0 N p.2 (W.node p)
def m (p : Ω × ℝ) := G.mean p.2 (W.node p)

section Masses
omit [MeasurableSingletonClass κ]

lemma marginal {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (f : Node N → ι → ℝ) :
    (∫ ω, f (W.node (ω,t)) (W.label (ω,t)) ∂P) =
      ∑ k, ∑ i, (G.block t).n t k i * f k i := by
  let J (ω : Ω) := (W.node (ω,t), W.label (ω,t))
  have hm : Measurable J :=
    (W.know.prodMk W.mark).comp (measurable_id.prodMk measurable_const)
  have h := atom_sum (μ:=P) hm (Function.uncurry f)
  rw [Fintype.sum_prod_type] at h
  simp only [J,Prod.mk.injEq,Function.uncurry,W.atom t ht] at h
  exact h

lemma marginal_node {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (f : Node N → ℝ) :
    (∫ ω, f (W.node (ω,t)) ∂P) = ∑ k, Q R.q N t k * f k := by
  have h := W.marginal ht (fun k _ => f k)
  simpa only [←Finset.sum_mul,G.columns ht] using h

lemma rows : R.Rows P N W.price W.A := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  intro f
  exact W.marginal_node (Ioc_subset_Icc_self ht) (fun k => f (site N k) (R.A0 N t k))

lemma projection_step : projection P W.node v G.mean := by
  filter_upwards [slices W.step,ae_restrict_mem measurableSet_Ioc] with t hs ht
  intro φ
  have h0 := Ioc_subset_Icc_self ht
  refine (integral_congr_ae (f:=fun ω => φ (W.node (ω,t)) * v (ω,t))
      (g:=fun ω => φ (W.node (ω,t)) * (G.block t).v (W.label (ω,t)))
      (hs.mono fun ω hω => congrArg (φ (W.node (ω,t)) * ·) hω)).trans ?_
  refine (W.marginal h0 (fun k i => φ k * (G.block t).v i)).trans ?_
  refine Eq.trans ?_ (W.marginal_node h0 (fun k => φ k * G.mean t k)).symm
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_left_comm, ← G.weight h0, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma projection_speed : projection P W.node d (R.A0 N) := by
  filter_upwards [slices W.speed,G.simultaneous] with t hs ht
  intro φ
  refine (integral_congr_ae (f:=fun ω => φ (W.node (ω,t)) * d (ω,t))
      (g:=fun ω => φ (W.node (ω,t)) * (G.block t).speed (W.node (ω,t)) (W.label (ω,t)) t)
      (hs.mono fun ω hω => congrArg (φ (W.node (ω,t)) * ·) hω)).trans ?_
  refine (W.marginal ht.1 (fun k i => φ k * (G.block t).speed k i t)).trans ?_
  refine Eq.trans ?_ (W.marginal_node ht.1 (fun k => φ k * R.A0 N t k)).symm
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_left_comm, ← ht.2.2 k, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end Masses

omit [MeasurableSingletonClass κ] [MeasurableSingletonClass ι] [IsProbabilityMeasure P] in
lemma factor : ∀ᵐ p ∂P.prod dt₁, d p = (W.A p / W.m p) * v p := by
  filter_upwards [W.step,W.speed,Measure.quasiMeasurePreserving_snd.ae G.simultaneous]
    with p hv hd h
  rw [hv,hd]
  exact h.2.1 _ _

theorem means (hv : Integrable v (P.prod dt₁)) (hd : Integrable d (P.prod dt₁)) :
    Means (P.prod dt₁) v d W.A W.m := by
  have ha : Measurable W.A := table_meas (G:=R.A0 N) R.A0_meas W.know
  have hm : Measurable W.m := table_meas (G:=G.mean) G.mean_meas W.know
  have hp : ∀ᵐ p ∂P.prod dt₁, 0 < W.m p := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae G.simultaneous] with p h
    exact G.mean_pos h.1 (W.node p)
  have ha' : ∀ᵐ p ∂P.prod dt₁, 0 ≤ W.A p := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae G.A0_nn] with p h
    exact h (W.node p)
  have hi := projected_int W.projection_speed hd ha ha'
  have hj := projected_int W.projection_step hv hm (hp.mono fun _ h => h.le)
  exact ⟨ha,hm,hi,hj,hp,W.factor,
    fun δ => projected_test W.projection_step hv hj (fun t k => G.mean t k < δ)
      (measurableSet_lt hm measurable_const),
    fun L => projected_test W.projection_speed hd hi
      (fun t k => L < R.A0 N t k / G.mean t k)
      (measurableSet_lt measurable_const (ha.div hm))⟩

end Observed
end LSV.RateControl
