module

public import Lane_RateUI.Encoding
public import Lane_RateUI.Policy
public import Lane_Flux.FactorWeight

@[expose] public section

/-! §6. The concrete base feeds the strictly positive Borel version of γG
into the preceding-interval dyadic grid. Only (A2) and the unit-horizon
normalization are used here. (A1) is used later to discard the replacement
on active times, not to bound the grid rates. -/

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

def weight (M : Market D) (γ : ℝ → ℝ) (z : Trail d r) (t : ℝ) : ℝ :=
  factorWeight M γ (t,(z (time t)).1)

lemma weight_meas (M : Market D) {γ : ℝ → ℝ} (hγ : Measurable γ) :
    Measurable (Function.uncurry (weight M γ)) := by
  have hm : Continuous (fun p : Trail d r × ℝ => p.1 (time p.2)) :=
    continuous_fst.eval (continuous_projIcc.comp continuous_snd)
  exact (factorWeight_meas M hγ).comp (measurable_snd.prodMk hm.fst.measurable)

lemma weight_pos (M : Market D) (γ : ℝ → ℝ) (z : Trail d r) (t : ℝ) :
    0 < weight M γ z t := factorWeight_pos _ _ _

lemma weight_stopped (M : Market D) (γ : ℝ → ℝ) {s t : I} (h : s ≤ t)
    (z : Trail d r) : weight M γ ((hist d r).cut t z) s = weight M γ z s := by
  unfold weight
  rw [time_coe]
  change factorWeight _ _ (_,(z (min s t)).1) = _
  rw [min_eq_left h]

lemma weight_int (C : Encoding N M) (hT : D.T = 1) {γ : ℝ → ℝ} (hγ : Measurable γ)
    (hi : ∀ᵐ ω ∂N.S.P, Integrable (fun t => factorWeight M γ (t,N.Y t ω)) (dt D.T)) :
    ∀ᵐ z ∂(C.Q : Measure (Trail d r)), Integrable (weight M γ z) dt₁ := by
  have h : MeasurableSet {z | Integrable (weight M γ z) dt₁} :=
    measurableSet_integrable (weight_meas M hγ).stronglyMeasurable
  rw [← C.preserves.map_eq,ae_map_iff C.measurable.aemeasurable h]
  rw [hT] at hi
  filter_upwards [C.agrees, Measure.quasiMeasurePreserving_fst.ae hi] with p hp hi'
  apply hi'.congr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))]
    with t ht
  rw [weight,time,projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht),hp]
  rfl

/-- Chosen strictly positive version with exactly the same γ for every mesh. -/
structure Feed (C : Encoding N M) where
  γ : ℝ → ℝ
  measurable : Measurable γ
  active : ∀ t ∈ M.active, 0 < γ t
  finite : ∀ᵐ z ∂(C.Q : Measure (Trail d r)), Integrable (weight M γ z) dt₁

theorem feed_exists (C : Encoding N M) (hT : D.T = 1) (h : A2 M N) : Nonempty (Feed C) := by
  obtain ⟨γ,hm,hp,hi⟩ := factorWeight_exists h
  exact ⟨⟨γ,hm,hp,weight_int C hT hm hi⟩⟩

namespace Feed
variable {C : Encoding N M} (V : Feed C)

abbrev v : Trail d r → ℝ → ℝ := weight M V.γ

lemma known : Measurable (Function.uncurry V.v) := weight_meas M V.measurable

lemma pos : ∀ᵐ z ∂(C.Q : Measure (Trail d r)).prod dt₁, 0 < V.v z.1 z.2 :=
  Eventually.of_forall fun _ => weight_pos _ _ _ _

def sequence : Steps (C.Q : Measure (Trail d r)) := steps V.v V.known V.pos V.finite

theorem history {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration I m} {b : Ω → Trail d r} {n : ℕ}
    (hb : ∀ k ≤ 2^(n+1), Measurable[ℱ (boundary n k)]
      ((hist d r).cut (boundary n k) ∘ b)) :
    History ℱ (V.v ∘ b) n :=
  (hist d r).lag_history V.known (fun _ _ h => weight_stopped _ _ h) hb

theorem is_predictable {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration I m} {b : Ω → Trail d r} {n : ℕ}
    (hb : ∀ k ≤ 2^(n+1), Measurable[ℱ (boundary n k)]
      ((hist d r).cut (boundary n k) ∘ b)) :
    IsStronglyPredictable ℱ (feed (V.v ∘ b) n) :=
  approximate_predictable (V.history hb)

end Feed
end Input
end LSV.RateControl
