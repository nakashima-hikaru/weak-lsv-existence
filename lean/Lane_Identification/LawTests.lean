module

public import Lane_Identification.ContinuousTests

@[expose] public section

/-!
# §8. Common drift and square-root approximations under separate path laws
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open scoped ENNReal BoundedContinuousFunction unitInterval

namespace LSV.Identification

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z]
    {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {ρ C B t T : ℝ} {N : ℕ}
    {F : JointSpace Z → ℝ} {ν : ProbabilityMeasure (JointSpace Z)}
    {νj : ℕ → ProbabilityMeasure (JointSpace Z)}

def observeClock {Ω : Type*} (J : Ω → JointSpace Z) (p : Ω × ℝ) : JointSpace Z × ℝ :=
  (J p.1,p.2)

def clampTest (C : ℝ) (hC : 0 ≤ C) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => min (max x 0) C, by fun_prop⟩ C (by
    intro x y
    change dist (min (max x 0) C) (min (max y 0) C) ≤ C
    have hx : min (max x 0) C ∈ Icc 0 C := ⟨le_min (le_max_right _ _) hC,min_le_right _ _⟩
    have hy : min (max y 0) C ∈ Icc 0 C := ⟨le_min (le_max_right _ _) hC,min_le_right _ _⟩
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2])

lemma StableTest.test_tendsto (hf : StableTest F) (hC : 0 ≤ C)
    (hF : ∀ w, F w ∈ Icc 0 C) (hμ : Tendsto νj atTop (𝓝 ν))
    (hc : ∀ᵐ w ∂(ν : Measure (JointSpace Z)), Continuous w.1) :
    Tendsto (fun j => ∫ w, F w ∂(νj j : Measure (JointSpace Z))) atTop
      (𝓝 (∫ w, F w ∂(ν : Measure (JointSpace Z)))) := by
  have ht := ProbabilityMeasure.tendsto_map_seq_of_ae_tendsto
    (Φn := fun _ => F) (Φ := F) hμ (fun _ => hf.1.aemeasurable) hf.1.aemeasurable
    (hc.mono fun w hw => hf.2 w hw)
  have hi := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 ht (clampTest C hC)
  have he (μ : ProbabilityMeasure (JointSpace Z)) :
      (∫ z, clampTest C hC z ∂(μ.map F : Measure ℝ)) =
      ∫ w, F w ∂(μ : Measure (JointSpace Z)) := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map hf.1.aemeasurable
      (clampTest C hC).continuous.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun w =>
      show min (max (F w) 0) C = F w by rw [max_eq_left (hF w).1,min_eq_left (hF w).2])
  simp only [he] at hi
  exact hi

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Ω → JointSpace Z}
    {Γ : ℕ → Type*} [∀ j, MeasurableSpace (Γ j)]
    {μ : (j : ℕ) → Measure (Γ j)} [∀ j, IsProbabilityMeasure (μ j)]
    {Jj : (j : ℕ) → Γ j → JointSpace Z}
    {y : ℝ → Z → E} {W : ℝ → Z → ℝ}

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] [IsProbabilityMeasure P] in
lemma push_integral (hJ : MeasurePreserving J P (ν : Measure (JointSpace Z)))
    (hf : Measurable F) :
    (∫ ω, F (J ω) ∂P) = ∫ w, F w ∂(ν : Measure (JointSpace Z)) := by
  rw [← integral_map hJ.measurable.aemeasurable hf.aestronglyMeasurable, hJ.map_eq]

omit [IsProbabilityMeasure P] [∀ j, IsProbabilityMeasure (μ j)] in
lemma StableTest.pull_tendsto (hf : StableTest F) (hC : 0 ≤ C)
    (hF : ∀ w, F w ∈ Icc 0 C) (hμ : Tendsto νj atTop (𝓝 ν))
    (hc : ∀ᵐ w ∂(ν : Measure (JointSpace Z)), Continuous w.1)
    (hJ : MeasurePreserving J P (ν : Measure (JointSpace Z)))
    (hJj : ∀ j, MeasurePreserving (Jj j) (μ j) (νj j : Measure (JointSpace Z))) :
    Tendsto (fun j => ∫ ω, F (Jj j ω) ∂μ j) atTop (𝓝 (∫ ω, F (J ω) ∂P)) := by
  rw [push_integral hJ hf.1]
  exact (hf.test_tendsto hC hF hμ hc).congr' (Eventually.of_forall fun j =>
    (push_integral (hJj j) hf.1).symm)

variable (q : ℝ × ℝ × E →ᵇ ℝ) (ℓ : ℝ × ℝ × Z →ᵇ ℝ)

omit [IsProbabilityMeasure P] [∀ j, IsProbabilityMeasure (μ j)] in
lemma score_tendsto (hy : ∀ s, Continuous (y s)) (hW : ∀ s, Continuous (W s))
    (ρ : ℝ) (N : ℕ) (t : ℝ) (hB : 0 ≤ B) (hμ : Tendsto νj atTop (𝓝 ν))
    (hc : ∀ᵐ w ∂(ν : Measure (JointSpace Z)), Continuous w.1)
    (hJ : MeasurePreserving J P (ν : Measure (JointSpace Z)))
    (hJj : ∀ j, MeasurePreserving (Jj j) (μ j) (νj j : Measure (JointSpace Z))) :
    Tendsto (fun j => score (μ j) t B (partialPay y W q ρ N t ∘ Jj j)
      (rateAt ℓ ∘ observeClock (Jj j))) atTop
      (𝓝 (score P t B (partialPay y W q ρ N t ∘ J) (rateAt ℓ ∘ observeClock J))) :=
  (score_test q ℓ hy hW ρ N t B).pull_tendsto hB
    (fun _ => ⟨le_min (sq_nonneg _) hB,min_le_right _ _⟩) hμ hc hJ hJj

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
lemma observeClock_meas (hJ : Measurable J) : Measurable (observeClock J) :=
  (hJ.comp measurable_fst).prodMk measurable_snd

lemma pull_rate_int (hJ : Measurable J) (t : ℝ) :
    Integrable (rateAt ℓ ∘ observeClock J) (segmentLaw P 0 t) := by
  refine Integrable.of_bound ((rateAt_meas ℓ).comp (observeClock_meas hJ)).aestronglyMeasurable
    ‖ℓ‖ (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  exact rateAt_bound ℓ _

lemma pull_root_lp (hJ : Measurable J) (t : ℝ) :
    MemLp (rootAt ℓ ∘ observeClock J) 2 (segmentLaw P 0 t) := by
  refine MemLp.of_bound ((rootAt_meas ℓ).comp (observeClock_meas hJ)).aestronglyMeasurable
    (√‖ℓ‖) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  exact rootAt_bound ℓ _

omit [SecondCountableTopology Z] in
lemma pull_watch_lp (hJ : Measurable J) (hy : ∀ s, Continuous (y s))
    (hρ : 0 ≤ ρ) (N : ℕ) (t : ℝ) :
    MemLp (tiled (watch y q ρ) ρ N ∘ observeClock J) 2 (segmentLaw P 0 t) := by
  refine MemLp.of_bound ((tiled_meas ρ (fun k _ => (watch_stable q hy ρ k).1)).comp
    (observeClock_meas hJ)).aestronglyMeasurable ‖q‖ (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  exact watch_bound q y hρ N _

lemma pull_energy (hJ : Measurable J) (hy : ∀ s, Continuous (y s))
    (hρ : 0 ≤ ρ) (N : ℕ) (t : ℝ) :
    energy P t (rootAt ℓ ∘ observeClock J) (tiled (watch y q ρ) ρ N ∘ observeClock J) =
      ∫ ω, (∫ s in Ioc 0 t, (rootAt ℓ (J ω,s) - tiled (watch y q ρ) ρ N (J ω,s))^2) ∂P :=
  integral_prod _ (((pull_root_lp (P := P) ℓ hJ t).sub
    (pull_watch_lp q hJ hy hρ N t)).integrable_sq)

lemma energy_tendsto (hy : ∀ s, Continuous (y s)) (hρ : 0 ≤ ρ)
    (N : ℕ) (t : ℝ) (hμ : Tendsto νj atTop (𝓝 ν))
    (hc : ∀ᵐ w ∂(ν : Measure (JointSpace Z)), Continuous w.1)
    (hJ : MeasurePreserving J P (ν : Measure (JointSpace Z)))
    (hJj : ∀ j, MeasurePreserving (Jj j) (μ j) (νj j : Measure (JointSpace Z))) :
    Tendsto (fun j => energy (μ j) t (rootAt ℓ ∘ observeClock (Jj j))
      (tiled (watch y q ρ) ρ N ∘ observeClock (Jj j))) atTop
      (𝓝 (energy P t (rootAt ℓ ∘ observeClock J) (tiled (watch y q ρ) ρ N ∘ observeClock J))) := by
  rw [pull_energy q ℓ hJ.measurable hy hρ]
  refine ((energy_test q ℓ hy hρ N t).pull_tendsto
    (C := (√‖ℓ‖ + ‖q‖)^2 * (volume.restrict (Ioc 0 t)).real univ) (by positivity)
    ?_ hμ hc hJ hJj).congr'
      (Eventually.of_forall fun j => (pull_energy q ℓ (hJj j).measurable hy hρ N t).symm)
  intro w
  refine ⟨integral_nonneg fun _ => sq_nonneg _, le_trans (le_abs_self _) ?_⟩
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs]
  exact energy_pointwise_bound q ℓ y hρ N _

end LSV.Identification
