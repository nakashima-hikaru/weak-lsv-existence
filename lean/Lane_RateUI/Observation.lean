module

public import Lane_RateUI.GridRates
public import Lane_RateUI.ObservedLimit

@[expose] public section

/-! Identification of the observed law input from the predictable block chain. -/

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

open LSV.Lag

namespace Blocks

variable (G : Blocks R N κ ι) {P : Measure Ω} [IsProbabilityMeasure P]


/-- The finite masses are tested at each time, including zero. -/
def AtomLaw (P : Measure Ω) (X : Ω → SkorokhodD01) (V : I → Ω → ℝ) : Prop :=
  ∀ t : I, ∀ k i, P.real {ω | current N X t ω = k ∧ G.mark V t ω = i} =
    (G.block t).n t k i

def realizations {v : Ω × ℝ → ℝ}
    (hx : Measurable X) (ha : ∀ t, Measurable[ℱ t] (fun ω => X ω t))
    (hv : IsStronglyPredictable ℱ V)
    (hs : ∀ᵐ p ∂P.prod dt₁, v p = V (Dyadic.time p.2) p.1)
    (hr : ∀ (t:I) ω, V t ω ∈ Set.range (G.block t).v)
    (hm : G.AtomLaw P X V) :
    Observed G P v (Function.uncurry (G.d X V)) where
  node p := current N X (Dyadic.time p.2) p.1
  label p := G.mark V (Dyadic.time p.2) p.1
  know := (readSite_meas N).comp (joint_eval_measurable.comp
    ((hx.comp measurable_fst).prodMk (Dyadic.time_meas.comp measurable_snd)))
  mark := Dyadic.pred_real (G.mark_pred hv)
  atom := by
    intro t ht k i
    dsimp only
    rw [Dyadic.time,projIcc_of_mem zero_le_one ht]
    exact hm ⟨t,ht⟩ k i
  step := by
    filter_upwards [hs,Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem
      (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1)))] with p he ht
    rw [he,Dyadic.time,projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht)]
    exact (decode_mem _ (hr ⟨_,Ioc_subset_Icc_self ht⟩ p.1)).symm
  speed := by
    filter_upwards [prior_current N P hx ha,Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1)))] with p he ht
    dsimp only [Function.uncurry,d,read]
    rw [he,Dyadic.time,projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht)]

end Blocks

namespace Dyadic
def feed (v : Ω → ℝ → ℝ) (n : ℕ) (t : I) (ω : Ω) := approximate n (v ω) t

abbrev labels (n : ℕ) (i : Fin ((n+1)^2)) := ((i.val:ℝ)+1)/size n

lemma labels_pos {n : ℕ} (i : Fin ((n+1)^2)) : 0 < labels n i :=
  div_pos (by positivity) (size_pos n)

lemma feed_mem (v : Ω → ℝ → ℝ) (n : ℕ) (t : I) (ω : Ω) :
    feed v n t ω ∈ Set.range (labels n) := by
  obtain ⟨i,h⟩ := finite_values n (v ω) t
  exact ⟨i,h.symm⟩

variable {Z : Type*} [MeasurableSpace Z] {Q₀ : Measure Z} [IsFiniteMeasure Q₀]
  {P : Measure Ω}

lemma pull_step (v : Z → ℝ → ℝ) (hv : Measurable (Function.uncurry v))
    (hp : ∀ᵐ z ∂Q₀.prod dt₁, 0 < v z.1 z.2) (hi : ∀ᵐ z ∂Q₀, Integrable (v z) dt₁)
    (B : Ω → Z) (n : ℕ) :
    ∀ᵐ p ∂P.prod dt₁, stepAt (steps v hv hp hi) n B p =
       feed (v ∘ B) n (time p.2) p.1 := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem
    (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1)))] with p ht
  rw [time,projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht)]
  rfl

end Dyadic
end LSV.RateControl
