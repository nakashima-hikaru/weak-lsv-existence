module

public import Lane_RateUI.PredictableRates

@[expose] public section

/-! From the block rates to the deterministic-time grid hypotheses.
The segment martingale and square-martingale laws remain inputs. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.BernsteinGrid

open scoped Classical

variable {κ ι : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {N : ℕ} {R : Reference} {Ω : Type*} {m : MeasurableSpace Ω}
  {ℱ : Filtration I m} {X : Ω → SkorokhodD01}
  {V : I → Ω → ℝ}

namespace Blocks

variable (G : Blocks R N κ ι) {P : Measure Ω} [IsProbabilityMeasure P]

def d (X : Ω → SkorokhodD01) (V : I → Ω → ℝ) (ω : Ω) (s : ℝ) :=
  G.read Block.speed X V (Dyadic.time s) ω

def a (X : Ω → SkorokhodD01) (V : I → Ω → ℝ) (ω : Ω) (s : ℝ) :=
  G.read Block.quad X V (Dyadic.time s) ω

def total (s : ℝ) := ∑ j, ∑ k, ∑ i, (G.segment j).speed k i s

omit [MeasurableSingletonClass κ] [MeasurableSingletonClass ι] [MeasurableSpace ι] in
lemma total_int : Integrable G.total :=
  integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun i _ => (G.segment j).speed_int k i

omit [MeasurableSingletonClass κ] [MeasurableSingletonClass ι] [MeasurableSpace ι] in
lemma speed_le_total (j : κ) (k : Node N) (i : ι) (s : ℝ) :
    (G.segment j).speed k i s ≤ G.total s := by
  have hn (l : κ) (h : Node N) (r : ι) := (G.segment l).speed_nonneg h r s
  exact (Finset.single_le_sum (fun r _ => hn j k r) (Finset.mem_univ i)).trans
    ((Finset.single_le_sum (fun h _ => Finset.sum_nonneg fun r _ => hn j h r)
      (Finset.mem_univ k)).trans (Finset.single_le_sum
        (fun l _ => Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun r _ => hn l h r)
        (Finset.mem_univ j)))

omit [MeasurableSingletonClass κ] [MeasurableSingletonClass ι] [MeasurableSpace ι] in
lemma nn (X : Ω → SkorokhodD01) (V : I → Ω → ℝ) (ω : Ω) (t : ℝ) :
    0 ≤ G.d X V ω t :=
  (G.block (Dyadic.time t)).speed_nonneg _ _ _

omit [MeasurableSingletonClass κ] [MeasurableSingletonClass ι] [MeasurableSpace ι] in
lemma quad_bound (X : Ω → SkorokhodD01) (V : I → Ω → ℝ) (ω : Ω) (t : ℝ) :
    G.a X V ω t ∈ Icc (0:ℝ) (2 * G.d X V ω t) :=
  ((G.block (Dyadic.time t)).characteristics (prior N X _ _) (G.mark V _ _) _).2.2

lemma d_meas (ha : ∀ t, Measurable[ℱ t] (fun ω => X ω t)) (hv : IsStronglyPredictable ℱ V) :
    Measurable (Function.uncurry (G.d X V)) :=
  Dyadic.pred_real (G.rates_pred ha hv).1.measurable

lemma a_meas (ha : ∀ t, Measurable[ℱ t] (fun ω => X ω t)) (hv : IsStronglyPredictable ℱ V) :
    Measurable (Function.uncurry (G.a X V)) :=
  Dyadic.pred_real (G.rates_pred ha hv).2.1.measurable

lemma d_int (P : Measure Ω) [IsProbabilityMeasure P]
    (ha : ∀ t, Measurable[ℱ t] (fun ω => X ω t)) (hv : IsStronglyPredictable ℱ V) :
    Integrable (Function.uncurry (G.d X V)) (rateLaw P) := by
  have ht : Integrable G.total dt₁ := G.total_int.restrict
  apply (ht.comp_snd P).mono' (G.d_meas ha hv).aestronglyMeasurable
  have h : ∀ᵐ t ∂dt₁, (Dyadic.time t:ℝ) = t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hi
    rw [Dyadic.time,projIcc_of_mem zero_le_one (Ioc_subset_Icc_self hi)]
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with p hp
  change ‖G.d X V p.1 p.2‖ ≤ G.total p.2
  rw [Real.norm_of_nonneg (G.nn X V _ _)]
  exact (G.speed_le_total (G.pick _) (prior N X _ _) (G.mark V _ _)
    (Dyadic.time p.2)).trans (congrArg G.total hp).le

lemma a_int (P : Measure Ω) [IsProbabilityMeasure P]
    (ha : ∀ t, Measurable[ℱ t] (fun ω => X ω t)) (hv : IsStronglyPredictable ℱ V) :
    Integrable (Function.uncurry (G.a X V)) (rateLaw P) := by
  apply ((G.d_int P ha hv).const_mul 2).mono' (G.a_meas ha hv).aestronglyMeasurable
  refine Eventually.of_forall fun p => ?_
  have h := G.quad_bound X V p.1 p.2
  exact (Real.norm_of_nonneg h.1).le.trans h.2

def compensated (X : Ω → SkorokhodD01) (V : I → Ω → ℝ) (t : I) (ω : Ω) : ℝ :=
  X ω t - X ω 0 + clock (G.d X V ω) t

def dynamics (hx : Measurable X) (ha : ∀ t, Measurable[ℱ t] (fun ω => X ω t))
    (hv : IsStronglyPredictable ℱ V)
    (hh : ∀ᵐ ω ∂P, ∀ t, X ω t ∈ Icc (0:ℝ) 1)
    (hm : Martingale (G.compensated X V) ℱ P)
    (hq : Martingale (fun t ω => (G.compensated X V t ω)^2 - clock (G.a X V ω) t) ℱ P) :
    Dynamics P ℱ X where
  d := G.d X V
  a := G.a X V
  M := G.compensated X V
  measurable_d := G.d_meas ha hv
  integrable_d := G.d_int P ha hv
  integrable_a := G.a_int P ha hv
  nonnegative := G.nn X V
  bracket_le ω t := (G.quad_bound X V ω t).2
  bounded := hh
  paths := hx
  adapted := ha
  increment := Eventually.of_forall fun _ _ => rfl
  mart := hm
  square := hq

end Blocks
end LSV.RateControl
