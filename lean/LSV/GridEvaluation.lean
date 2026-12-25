module

public import LSV.GridPathlimit

@[expose] public section

/-!
# §7. Moving evaluations and the extended continuous mapping theorem

The observation times below may move with the mesh. This includes finitely
many times stopped at the delayed endpoint of a shrinking grid interval.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace LSV.GridStop

lemma moving_eval {x : SkorokhodD01} {y : ℕ → SkorokhodD01} {s : ℕ → I} {t : I}
    (hc : ContinuousAt x t) (hy : Tendsto y atTop (𝓝 x)) (hs : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n ↦ y n (s n)) atTop (𝓝 (x t)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ,hδ,hc'⟩ := Metric.continuousAt_iff.1 hc (ε/2) (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.1 hy (min (δ/2) (ε/2))
    (lt_min (half_pos hδ) (half_pos hε)), Metric.tendsto_nhds.1 hs (δ/2) (half_pos hδ)]
    with n hn hs'
  rw [dist_comm, SkorokhodD01.dist_eq] at hn
  obtain ⟨l,hl⟩ := exists_timeChange01_skorokhodJ1Cost_lt hn
  have h₁ : dist (l (s n)) (s n) < δ/2 :=
    (abs_timeChange_sub_le_skorokhodJ1Cost x (y n) l (s n)).trans_lt
      (hl.trans_le (min_le_left _ _))
  have h₂ : dist (l (s n)) t < δ := by
    linarith [dist_triangle (l (s n)) (s n) t]
  have h₃ : dist (x (l (s n))) (y n (s n)) < ε/2 := by
    rw [Real.dist_eq]
    exact (abs_apply_sub_le_skorokhodJ1Cost x (y n) l (s n)).trans_lt
      (hl.trans_le (min_le_right _ _))
  rw [dist_comm] at h₃
  linarith [dist_triangle (y n (s n)) (x (l (s n))) (x t), hc' h₂]

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z]
  {μ : ℕ → ProbabilityMeasure (SkorokhodD01 × Z)}
  {ν : ProbabilityMeasure (SkorokhodD01 × Z)}

theorem finite_eval_law {κ : Type*} [Fintype κ] {s : ℕ → κ → I} {t : κ → I}
    (hμ : Tendsto μ atTop (𝓝 ν))
    (hc : ∀ᵐ w ∂(ν : Measure (SkorokhodD01 × Z)), Continuous w.1)
    (hs : ∀ k, Tendsto (fun n ↦ s n k) atTop (𝓝 (t k))) :
    Tendsto (fun n ↦ (μ n).map (fun w ↦ (fun k ↦ w.1 (s n k), w.2))) atTop
      (𝓝 (ν.map (fun w ↦ (fun k ↦ w.1 (t k), w.2)))) := by
  have hm (r : κ → I) :
      Measurable (fun w : SkorokhodD01 × Z ↦ (fun k ↦ w.1 (r k), w.2)) :=
    (Measurable.of_eval (fun k ↦ (SkorokhodD01.measurable_eval (r k)).comp
      measurable_fst)).prodMk measurable_snd
  refine ProbabilityMeasure.tendsto_map_seq_of_ae_tendsto hμ
    (fun n ↦ (hm (s n)).aemeasurable) (hm t).aemeasurable ?_
  filter_upwards [hc] with w hw
  intro u hu
  exact (tendsto_pi_nhds.2 (fun k ↦ moving_eval (hw.continuousAt)
    hu.fst_nhds (hs k))).prodMk_nhds hu.snd_nhds

theorem evaluation_law {s : ℕ → I} {t : I}
    (hμ : Tendsto μ atTop (𝓝 ν))
    (hc : ∀ᵐ w ∂(ν : Measure (SkorokhodD01 × Z)), Continuous w.1)
    (hs : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n ↦ (μ n).map (fun w ↦ (w.1 (s n), w.2))) atTop
      (𝓝 (ν.map (fun w ↦ (w.1 t, w.2)))) := by
  have hm (r : I) : Measurable (fun w : SkorokhodD01 × Z ↦ (w.1 r, w.2)) :=
    ((SkorokhodD01.measurable_eval r).comp measurable_fst).prodMk measurable_snd
  refine ProbabilityMeasure.tendsto_map_seq_of_ae_tendsto hμ
    (fun n ↦ (hm (s n)).aemeasurable) (hm t).aemeasurable ?_
  filter_upwards [hc] with w hw
  intro u hu
  exact (moving_eval hw.continuousAt hu.fst_nhds hs).prodMk_nhds hu.snd_nhds

lemma identify_marginal {q : ProbabilityMeasure ℝ} {t : I}
    (hμ : Tendsto μ atTop (𝓝 ν))
    (hc : ∀ᵐ w ∂(ν : Measure (SkorokhodD01 × Z)), Continuous w.1)
    (hq : Tendsto (fun n ↦ (μ n).map (fun w ↦ w.1 t)) atTop (𝓝 q)) :
    ν.map (fun w ↦ w.1 t) = q := by
  refine tendsto_nhds_unique ?_ hq
  have hm : Measurable (fun w : SkorokhodD01 × Z ↦ w.1 t) :=
    (SkorokhodD01.measurable_eval t).comp measurable_fst
  refine ProbabilityMeasure.tendsto_map_seq_of_ae_tendsto hμ
    (fun _ ↦ hm.aemeasurable) hm.aemeasurable ?_
  filter_upwards [hc] with w hw
  intro u hu
  exact moving_eval hw.continuousAt hu.fst_nhds tendsto_const_nhds

end LSV.GridStop
