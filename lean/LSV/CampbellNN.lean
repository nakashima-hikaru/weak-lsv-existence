module

public import LSV.Arrows

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace LSV.Arrows
variable {E : Type} [MeasurableSpace E] [Nonempty E]

/-! # Strict-past insertion formula.
A finite-clock compensator identity without any boundedness assumption on
the clock density. The deletion argument is for padded trajectories; it
does not assume that a jump-chain observable is a function of a random
measure. -/

variable {τ : E → ℝ} {G : E → Sample E → ℝ≥0∞}

theorem single_insertion (Q : Measure E) [IsProbabilityMeasure Q]
    (hG : Measurable (Function.uncurry G)) (hc : Causal τ G)
    {n : ℕ} (i : Fin (n+1)) :
    ∫⁻ x, G (x i) (fill (n+1) x) ∂iid Q (n+1) =
      ∫⁻ x, ∫⁻ e, G e (fill n x) ∂Q ∂iid Q n := by
  let f : E × (Fin n → E) → ℝ≥0∞ := fun a ↦ G a.1 (fill n a.2)
  have hf : Measurable f := hG.comp
    (measurable_fst.prodMk ((measurable_fill n).comp measurable_snd))
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ Q) i
  refine (lintegral_congr ?_).trans ((hp.lintegral_comp hf).trans ?_)
  · intro x
    exact hc (x i) _ (fill n (i.removeNth x))
      (agree_erase x i (p := fun a ↦ τ a < τ (x i)) (lt_irrefl _))
  · rw [lintegral_prod_symm _ hf.aemeasurable]

theorem sum_insertion (Q : Measure E) [IsProbabilityMeasure Q]
    (hG : Measurable (Function.uncurry G)) (hc : Causal τ G) (n : ℕ) :
    ∫⁻ x, total (fill n x) (fun e ↦ G e (fill n x)) ∂iid Q n =
      (n : ℝ≥0∞) * ∫⁻ x, ∫⁻ e, G e (fill (n-1) x) ∂Q ∂iid Q (n-1) := by
  simp_rw [total_fill]
  cases n with
  | zero => simp
  | succ n =>
    rw [lintegral_finsetSum (f := fun (i : Fin (n+1)) (x : Fin (n+1) → E) ↦ G (x i) (fill (n+1) x)) _ (fun i _ ↦ hG.comp
      ((measurable_pi_apply i).prodMk (measurable_fill (n+1))))]
    simp_rw [single_insertion Q hG hc]
    simp [nsmul_eq_mul]

theorem campbell_nn (Λ : Measure E) [IsFiniteMeasure Λ]
    (hG : Measurable (Function.uncurry G)) (hc : Causal τ G) :
    ∫⁻ ω, total ω (fun e ↦ G e ω) ∂sample Λ =
      ∫⁻ ω, ∫⁻ e, G e ω ∂Λ ∂sample Λ := by
  let Q := location Λ
  have hswap : Measurable (Function.uncurry (fun ω e ↦ G e ω)) :=
    hG.comp measurable_swap
  have hm : Measurable (fun ω ↦ total ω (fun e ↦ G e ω)) := measurable_total measurable_id hswap
  let f : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ x, ∫⁻ e, G e (fill (n-1) x) ∂Q ∂iid Q (n-1)
  rw [sample_integral Λ hm]
  simp_rw [sum_insertion (location Λ) hG hc]
  change (∫⁻ n : ℕ, ((fun k : ℕ ↦ (k : ℝ≥0∞)) * f) n ∂poissonMeasure (rate Λ)) = _
  rw [← lintegral_withDensity_eq_lintegral_mul _ Measurable.of_discrete Measurable.of_discrete,
    TauCeti.Probability.withDensity_natCast_poissonMeasure, lintegral_smul_measure,
    lintegral_map Measurable.of_discrete Measurable.of_discrete, smul_eq_mul]
  have eQ (ω : Sample E) :
      ∫⁻ e, G e ω ∂Λ = (rate Λ : ℝ≥0∞) * ∫⁻ e, G e ω ∂Q := by
    rw [← smul_eq_mul, ← lintegral_smul_measure, scaled_location]
  simp_rw [eQ]
  rw [lintegral_const_mul _ hswap.lintegral_prod_right,
    sample_integral Λ hswap.lintegral_prod_right]
  rfl

end LSV.Arrows
