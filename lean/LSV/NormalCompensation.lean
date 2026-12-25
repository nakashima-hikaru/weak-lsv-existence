module

public import LSV.NormalDominated
public import LSV.NormalExpansion
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section

/-!
# Lemma 6.1. Conditional compensation

The deterministic bracket means exactly that K²−t is a martingale.
The linear and compensated quadratic terms have zero expectation
against every bounded predictable complex multiplier.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.NormalStep

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {K : I → Ω → ℝ} {ℱ : Filtration I m} {s t : I} {e : ℝ}

/-- All-time jump bound on a single probability-one set. -/
structure SmallJumps (K : I → Ω → ℝ) (ℱ : Filtration I m) (P : Measure Ω) (e : ℝ) : Prop where
  start : ∀ᵐ ω ∂P, K 0 ω = 0
  mart : Martingale K ℱ P
  bracket : Martingale (fun t ω ↦ (K t ω)^2 - (t : ℝ)) ℱ P
  paths : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ K t ω)
  jumps : ∀ᵐ ω ∂P, ∀ t : I, |K t ω - Function.leftLim (fun v ↦ K v ω) t| ≤ e

omit [IsProbabilityMeasure P] in
lemma increment_zero {X : I → Ω → ℝ} (hM : Martingale X ℱ P) (hst : s ≤ t) :
    P[X t - X s | ℱ s] =ᵐ[P] 0 := by
  filter_upwards [condExp_sub (hM.integrable t) (hM.integrable s) (ℱ s),
    hM.condExp_ae_eq hst, hM.condExp_ae_eq (le_refl s)] with ω hω ht hs
  simpa only [Pi.sub_apply, ht, hs, sub_self, Pi.zero_apply] using hω

lemma orthog {d : Ω → ℝ} {w : Ω → ℂ} {C : ℝ}
    (hi : Integrable d P) (hz : P[d | ℱ s] =ᵐ[P] 0)
    (hm : StronglyMeasurable[ℱ s] w) (hb : ∀ ω, ‖w ω‖ ≤ C) :
    Integrable (d • w) P ∧ (∫ ω, (d • w) ω ∂P) = 0 := by
  have h := hi.smul_bdd C (hm.mono (ℱ.le s)).aestronglyMeasurable (Eventually.of_forall hb)
  refine ⟨h, ?_⟩
  have h' : P[d • w | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [condExp_smul_of_aestronglyMeasurable_right hi h
      hm.aestronglyMeasurable, hz] with ω hω h0
    change _ = P[d | ℱ s] ω • w ω at hω
    rw [hω, h0]
    simp
  rw [← integral_condExp (ℱ.le s), integral_congr_ae h']
  simp

lemma SmallJumps.sq (H : SmallJumps K ℱ P e) (t : I) :
    MemLp (K t) 2 P := by
  apply (memLp_two_iff_integrable_sq ((H.mart.1 t).mono (ℱ.le t)).aestronglyMeasurable).2
  simpa [Pi.add_def] using (H.bracket.integrable t).add (integrable_const (t : ℝ))

def centered (K : I → Ω → ℝ) (s t : I) (ω : Ω) :=
  (K t ω - K s ω)^2 - ((t:ℝ) - (s:ℝ))

lemma SmallJumps.centered_int (H : SmallJumps K ℱ P e) (s t : I) :
    Integrable (centered K s t) P := by
  have h := (H.sq t).sub (H.sq s)
  exact ((memLp_two_iff_integrable_sq h.aestronglyMeasurable).1 h).sub (integrable_const _)

lemma SmallJumps.centered_zero (H : SmallJumps K ℱ P e) (hst : s ≤ t) :
    P[centered K s t | ℱ s] =ᵐ[P] 0 := by
  let A := fun t : I ↦ fun ω ↦ (K t ω)^2 - (t : ℝ)
  let W := fun ω ↦ 2 * K s ω
  have hm : StronglyMeasurable[ℱ s] W := (H.mart.1 s).const_mul 2
  have hi : Integrable (W * (K t - K s)) P :=
    ((H.sq s).const_mul 2).integrable_mul ((H.sq t).sub (H.sq s))
  have hce := condExp_mul_of_stronglyMeasurable_left hm hi
    ((H.mart.integrable t).sub (H.mart.integrable s))
  have hs : centered K s t = (A t - A s) - W * (K t - K s) := by
    funext ω
    simp only [centered,A,W,Pi.sub_apply,Pi.mul_apply]
    ring
  rw [hs]
  filter_upwards [condExp_sub ((H.bracket.integrable t).sub (H.bracket.integrable s)) hi (ℱ s),
    increment_zero H.bracket hst, hce, increment_zero H.mart hst] with ω h1 h2 h3 h4
  simpa only [A, Pi.sub_apply, h2, h3, Pi.mul_apply, h4, Pi.zero_apply, mul_zero, sub_zero] using h1

lemma SmallJumps.isometry (H : SmallJumps K ℱ P e) (hst : s ≤ t) :
    (∫ ω, (K t ω - K s ω)^2 ∂P) = (t:ℝ) - (s:ℝ) := by
  have h : (∫ ω, centered K s t ω ∂P) = 0 := by
    rw [← integral_condExp (ℱ.le s), integral_congr_ae (H.centered_zero hst)]
    simp
  have h2 := (H.sq t).sub (H.sq s)
  have hi : Integrable (fun ω ↦ (K t ω - K s ω)^2) P :=
    (memLp_two_iff_integrable_sq h2.aestronglyMeasurable).1 h2
  unfold centered at h
  rw [integral_sub hi (integrable_const _)] at h
  simpa using sub_eq_zero.mp h

def bet (θ : ℝ) (K : I → Ω → ℝ) (s t : I) (ω : Ω) :=
  heat θ t (K s ω) * center θ (K t ω - K s ω) ((t:ℝ) - (s:ℝ))

theorem SmallJumps.bet_zero (H : SmallJumps K ℱ P e) (hst : s ≤ t)
    (θ : ℝ) {D : Set Ω} (hD : MeasurableSet[ℱ s] D) :
    Integrable (D.indicator (bet θ K s t)) P ∧
    (∫ ω, D.indicator (bet θ K s t) ω ∂P) = 0 := by
  let w := fun a : ℂ ↦ D.indicator (fun ω ↦ heat θ t (K s ω) * a)
  have hm (a) : StronglyMeasurable[ℱ s] (w a) :=
    (((continuous_heat θ t).comp_stronglyMeasurable (H.mart.1 s)).mul_const a).indicator hD
  have hb (a) (ω) : ‖w a ω‖ ≤ ‖a‖ := by
    by_cases hd : ω ∈ D
    · rw [show w a ω = _ from indicator_of_mem hd _, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (heat_norm _ _ t.property.2)
    · rw [show w a ω = 0 from indicator_of_notMem hd _, norm_zero]
      exact norm_nonneg _
  have h1 := orthog ((H.mart.integrable t).sub (H.mart.integrable s))
    (increment_zero H.mart hst) (hm (linear θ)) (hb _)
  have h2 := orthog (H.centered_int s t) (H.centered_zero hst) (hm (halfSq θ)) (hb _)
  have h3 : D.indicator (bet θ K s t) =
      ((K t - K s) • w (linear θ)) - (centered K s t • w (halfSq θ)) := by
    funext ω
    change _ = (K t ω - K s ω) • w (linear θ) ω - centered K s t ω • w (halfSq θ) ω
    by_cases h : ω ∈ D
    · simp only [w, bet, center, centered, indicator_of_mem h,
        Complex.real_smul]
      ring
    · simp [w,h]
  rw [h3]
  refine ⟨h1.1.sub h2.1, ?_⟩
  simp only [Pi.sub_apply]
  rw [integral_sub h1.1 h2.1, h1.2, h2.2, sub_zero]

end LSV.NormalStep
