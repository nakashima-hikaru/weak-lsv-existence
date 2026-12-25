module

public import Lane_RateUI.Past
public import Lane_RateUI.TimeMesh

@[expose] public section

/-! §7 Delayed grid centering and transfer to stopped observation tests
under moving probability laws. The base weight may be Borel and unbounded,
provided it is integrable for the shared marginal. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.Glue
open scoped BoundedContinuousFunction
namespace Past

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] (H : Stops Z)

namespace Stops

variable {ι : Type} [Fintype ι] {M : ℕ → ProbabilityMeasure (joint Z)}
  {ν : ProbabilityMeasure (joint Z)} {Q : ProbabilityMeasure Z} {q : I → ProbabilityMeasure ℝ}

def extend (r : ι → I) (t : I) (w : joint Z) : ((ι → ℝ) × Z) × Z :=
  (H.obs r t w,w.2)

omit [SecondCountableTopology Z] in
lemma extend_meas (r : ι → I) (t : I) : Measurable (H.extend r t) :=
  (H.obs_meas r t).prodMk measurable_snd

def watch (ν : ProbabilityMeasure (joint Z)) (r : ι → I) (t : I) :=
  ν.map (H.extend r t)

omit [SecondCountableTopology Z] in
lemma watch_base (ν : ProbabilityMeasure (joint Z)) (r : ι → I) (t : I) :
    (H.watch ν r t).map Prod.snd = ν.map Prod.snd := by
  apply Subtype.ext
  change ((ν : Measure (joint Z)).map (H.extend r t)).map Prod.snd =
    (ν : Measure (joint Z)).map Prod.snd
  rw [Measure.map_map measurable_snd (H.extend_meas r t)]
  rfl

lemma watch_law {s : ℕ → I} {t : I} (r : ι → I)
    (L : ContinuousLimit q Q M ν) (hs : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => H.watch (M n) r (s n)) atTop (𝓝 (H.watch ν r t)) := by
  refine ProbabilityMeasure.tendsto_map_seq_of_ae_tendsto L.weak
    (fun n => (H.extend_meas r (s n)).aemeasurable) (H.extend_meas r t).aemeasurable ?_
  filter_upwards [L.paths] with w hw
  intro u hu
  refine Tendsto.prodMk_nhds (Tendsto.prodMk_nhds ?_ ?_) hu.snd_nhds
  · exact tendsto_pi_nhds.2 (fun i => moving_eval hw.1.continuousAt hu.fst_nhds
      (tendsto_const_nhds.min hs))
  · exact (H.continuous.tendsto _).comp (hs.prodMk_nhds hu.snd_nhds)

def pairing (ν : ProbabilityMeasure (joint Z)) (r : ι → I) (t : I)
    (Ψ : ((ι → ℝ) × Z) →ᵇ ℝ) (z : Z → ℝ) :=
  ∫ w, Ψ (H.obs r t w) * z w.2 ∂(ν : Measure (joint Z))

lemma lift (ν : ProbabilityMeasure (joint Z)) (r : ι → I) (t : I)
    (Ψ : ((ι → ℝ) × Z) →ᵇ ℝ) {z : Z → ℝ} (hz : Measurable z) :
    FixedBase.test (H.watch ν r t) (Ψ.compContinuous ⟨Prod.fst,continuous_fst⟩) Prod.snd z =
    H.pairing ν r t Ψ z :=
  integral_map (H.extend_meas r t).aemeasurable
    ((Ψ.continuous.measurable.comp measurable_fst).mul
      (hz.comp measurable_snd)).aestronglyMeasurable

lemma pairing_tendsto {s : ℕ → I} {t : I} (r : ι → I)
    (L : ContinuousLimit q Q M ν) (hs : Tendsto s atTop (𝓝 t))
    (Ψ : ((ι → ℝ) × Z) →ᵇ ℝ) {z : Z → ℝ} (hz : Measurable z)
    (hi : Integrable z (Q : Measure Z)) :
    Tendsto (fun n => H.pairing (M n) r (s n) Ψ z) atTop (𝓝 (H.pairing ν r t Ψ z)) := by
  have h := FixedBase.fixed_test_limit (Q:=Q) (p:=Prod.snd) (H.watch_law r L hs)
    continuous_snd (fun n => by rw [H.watch_base,L.fixed])
    (by rw [H.watch_base,L.base]) (Ψ.compContinuous ⟨Prod.fst,continuous_fst⟩) hi
  simp only [H.lift ν r t Ψ hz,fun n => H.lift (M n) r (s n) Ψ hz] at h
  exact h

/-- Endpoint-wise input from the glued laws. -/
def atGrid (Q : ProbabilityMeasure Z) (μ : ProbabilityMeasure (joint Z)) (n : ℕ) : Prop :=
  ∀ k ≤ 2^(n+1), ∀ z : Z → ℝ, Measurable z →
    Centered (Q : Measure Z) (H.cut (Dyadic.boundary n k)) z →
    ∀ (ι : Type) [Fintype ι] (r : ι → I) (Ψ : ((ι → ℝ) × Z) →ᵇ ℝ),
      (∀ x, ‖Ψ x‖ ≤ 1) → H.pairing μ r (Dyadic.boundary n k) Ψ z = 0

lemma pairing_zero {φ : ℕ → ℕ} (L : ContinuousLimit q Q M ν) (hm : StrictMono φ)
    (hg : ∀ n, H.atGrid Q (M n) (φ n)) (t : I) {z : Z → ℝ} (hz : Measurable z)
    (hc : Centered (Q : Measure Z) (H.cut t) z) (r : ι → I) (Ψ : ((ι → ℝ) × Z) →ᵇ ℝ)
    (hb : ∀ x, ‖Ψ x‖ ≤ 1) : H.pairing ν r t Ψ z = 0 := by
  have hp := H.pairing_tendsto r L ((Dyadic.delayed_limit t).comp hm.tendsto_atTop) Ψ hz hc.1
  have hzero (n : ℕ) : H.pairing (M n) r (Dyadic.delayed (φ n) t) Ψ z = 0 := by
    refine hg n _ (Dyadic.index_le _ _) z hz ?_ ι r Ψ hb
    have h := hc.less (H.cut_meas (Dyadic.delayed (φ n) t))
    rw [show H.cut (Dyadic.delayed (φ n) t) ∘ H.cut t =
      H.cut (Dyadic.delayed (φ n) t) from funext (H.nest (Dyadic.delayed_le _ _))] at h
    exact h
  exact tendsto_nhds_unique hp (tendsto_const_nhds.congr' (Eventually.of_forall
    (fun n => (hzero n).symm)))

end Stops
end Past
end LSV.RateControl
