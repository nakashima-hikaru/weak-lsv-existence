module

public import Lane_RateUI.DriftMoment
public import Lane_RateUI.Means

@[expose] public section

/-! Removing the large-normalizer set by (driftL2). -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop


variable {Ω Z : Type*} [m : MeasurableSpace Ω] [MeasurableSpace Z]
  {P : Measure Ω} {Q : Measure Z}

lemma pull_integral {b : Ω → Z} (hb : MeasurePreserving b P Q)
    {f : Z → ℝ} (hi : Integrable f Q) : (∫ x, f (b x) ∂P) = ∫ z, f z ∂Q := by
  have hm : AEStronglyMeasurable f (P.map b) := hb.map_eq.symm ▸ hi.aestronglyMeasurable
  have h := integral_map hb.measurable.aemeasurable hm
  rw [hb.map_eq] at h
  exact h.symm

theorem event_cauchy [IsFiniteMeasure P] {s : Set Ω} (hs : MeasurableSet s)
    {f : Ω → ℝ} (hf : Integrable f P) (hf₂ : Integrable (fun x => f x ^ 2) P)
    (hp : ∀ x, 0 ≤ f x) :
    (∫ x, s.indicator f x ∂P) ≤
      Real.sqrt (∫ x, f x ^ 2 ∂P) * Real.sqrt (∫ x, event s x ∂P) := by
  have hq (x : Ω) : (event s x)^2 = event s x := by
    classical
    unfold event
    rw [indicator_apply]
    split <;> simp
  have hq' : Integrable (fun x => event s x ^ 2) P := by
    simp only [hq]
    exact event_int hs
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=P) Real.HolderConjugate.two_two
    (f:=f) (g:=event s) (Eventually.of_forall hp) (Eventually.of_forall (event_nn _))
    (by rw [ENNReal.ofReal_ofNat]; exact (memLp_two_iff_integrable_sq
      hf.aestronglyMeasurable).mpr hf₂)
    (by rw [ENNReal.ofReal_ofNat]; exact (memLp_two_iff_integrable_sq
      (event_int hs).aestronglyMeasurable).mpr hq')
  have he (x : Ω) : f x * event s x = s.indicator f x := by
    classical
    by_cases hx : x ∈ s <;> simp [event,hx]
  simp only [he,Real.rpow_two,hq,← Real.sqrt_eq_rpow] at h
  exact h

variable [IsProbabilityMeasure P] {ℱ : Filtration I m} {X : Ω → SkorokhodD01}

lemma clock_event (D : Dynamics P ℱ X) {s : Set Ω} (hs : MeasurableSet s) :
    (∫ p, (Prod.fst ⁻¹' s).indicator (Function.uncurry D.d) p ∂P.prod dt₁)
      = ∫ x, s.indicator (fun x => clock (D.d x) 1) x ∂P := by
  rw [integral_prod _ (D.integrable_d.indicator (hs.preimage measurable_fst))]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ s
  · simp [hx, Function.uncurry, clock]
  · simp [hx]

theorem normalizer_bound (D : Dynamics P ℱ X) (S : Steps Q) {B : Ω → Z}
    (hb : MeasurePreserving B P Q) {Λ : ℝ}
    (hm : (∫ p, Function.uncurry D.d p ∂rateLaw P) ≤ Λ) (K : ℝ) :
    (∫ p, {p : Ω × ℝ | K < S.C (B p.1)}.indicator (Function.uncurry D.d) p ∂P.prod dt₁) ≤
      Real.sqrt (4*Λ+2) * Real.sqrt (∫ z, if K < S.C z then (1:ℝ) else 0 ∂Q) := by
  have : IsFiniteMeasure Q := by rw [← hb.map_eq]; infer_instance
  let s := {x : Ω | K < S.C (B x)}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (S.measurable_C.comp hb.measurable)
  have ev : (∫ x, event s x ∂P) = ∫ z, if K < S.C z then (1:ℝ) else 0 ∂Q := by
    let f : Z → ℝ := fun z => if K < S.C z then 1 else 0
    have hi : Integrable f Q := (integrable_const (1:ℝ)).indicator
      (measurableSet_lt measurable_const S.measurable_C)
    exact pull_integral hb hi
  have hd : Integrable (fun x => clock (D.d x) 1) P :=
    sampled_clock_integrable D.integrable_d (isFiniteStoppingTimeOn_const ℱ 1)
  obtain ⟨hd₂,hu⟩ := drift_L2 D
  erw [← ev,clock_event D hs]
  refine (event_cauchy hs hd hd₂ (fun x => integral_nonneg (D.nonnegative x))).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)

omit [IsProbabilityMeasure P] in
lemma normalizer_small [IsFiniteMeasure Q] (S : Steps Q) (Λ : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ K : ℝ, 1 ≤ K ∧ Real.sqrt (4*Λ+2) *
      Real.sqrt (∫ z, if K < S.C z then (1:ℝ) else 0 ∂Q) ≤ e := by
  have h := (mass_lim (μ:=Q) S.measurable_C).sqrt.const_mul (Real.sqrt (4*Λ+2))
  rw [Real.sqrt_zero,mul_zero] at h
  obtain ⟨k,hk,h1⟩ := ((h.eventually_le_const he).and (eventually_ge_atTop 1)).exists
  exact ⟨k,by exact_mod_cast h1,hk⟩

end LSV.RateControl
