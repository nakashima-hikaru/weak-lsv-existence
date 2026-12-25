/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
The auxiliary rigidity argument: the probability law on one row of a Young measure.
Here P and Q are genuine random probability measures, not finitely
supported approximations. The defect inequality is the remaining input
from the weak limits on the base.
-/
module

public import Lane_Rigidity.Barycentre
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Rigidity
variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

/-- Fubini for the evaluation of a random law, including integrability
of the resulting real observation. -/
theorem mean_integral {μ : Measure Ω} {P : Kernel Ω α} {f : α → ℝ}
    (hi : Integrable f (P ∘ₘ μ)) :
    Integrable (fun ω => ∫ x, f x ∂P ω) μ ∧
    (∫ x, f x ∂(P ∘ₘ μ)) = ∫ ω, ∫ x, f x ∂P ω ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  exact ⟨hi.integral_comp,Kernel.integral_comp hi⟩

/-- Twice the law L in the auxiliary rigidity argument, before averaging. -/
def pairKernel (P Q : Kernel Ω α) := (P ×ₖ Q) + (Q ×ₖ P)

instance finite_pairKernel (P Q : Kernel Ω α) [IsMarkovKernel P] [IsMarkovKernel Q] :
    IsFiniteKernel (pairKernel P Q) := by unfold pairKernel; infer_instance

theorem pairKernel_apply (P Q : Kernel Ω α) [IsMarkovKernel P] [IsMarkovKernel Q] (ω : Ω) :
    pairKernel P Q ω = symPair (P ω) (Q ω) := by
  change (P ×ₖ Q) ω + (Q ×ₖ P) ω = _
  rw [Kernel.prod_apply,Kernel.prod_apply,symPair]

variable (μ : Measure Ω) [IsProbabilityMeasure μ]
  (P Q : Kernel Ω α) [IsMarkovKernel P] [IsMarkovKernel Q]

omit [IsProbabilityMeasure μ] in
theorem mean_pair_symmetric : SymmetricCells (pairKernel P Q ∘ₘ μ) := by
  intro s t hs ht
  rw [Measure.bind_apply (hs.prod ht) (pairKernel P Q).aemeasurable,
    Measure.bind_apply (ht.prod hs) (pairKernel P Q).aemeasurable]
  exact lintegral_congr fun ω => by
    rw [pairKernel_apply]
    exact symPair_symmetric _ _ s t hs ht

omit [IsProbabilityMeasure μ] in
theorem mean_pair_fst : (pairKernel P Q ∘ₘ μ).fst = (P ∘ₘ μ) + (Q ∘ₘ μ) := by
  rw [← Measure.add_comp]
  ext s hs
  rw [Measure.fst_apply hs,
    Measure.bind_apply (measurable_fst hs) (pairKernel P Q).aemeasurable,
    Measure.bind_apply hs (P+Q).aemeasurable]
  exact lintegral_congr fun ω => by
    rw [pairKernel_apply,← Measure.fst_apply hs,symPair_fst]
    rfl

omit [IsProbabilityMeasure μ] in
theorem mean_pair_snd : (pairKernel P Q ∘ₘ μ).snd = (P ∘ₘ μ) + (Q ∘ₘ μ) := by
  rw [← Measure.add_comp]
  ext s hs
  rw [Measure.snd_apply hs,
    Measure.bind_apply (measurable_snd hs) (pairKernel P Q).aemeasurable,
    Measure.bind_apply hs (P+Q).aemeasurable]
  exact lintegral_congr fun ω => by
    rw [pairKernel_apply,← Measure.snd_apply hs,symPair_snd]
    rfl

/-- Random exact size bias. The positive normalizer is retained even
when no expectation of it has yet been proved to exist. -/
def ExactBias (v : α → ℝ) (M : Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂μ, 0 < M ω ∧ (P ω).withDensity (density v) = ENNReal.ofReal (M ω) • Q ω

/-- Bounded tests can be integrated against either barycentre. -/
theorem bounded_integrable (R : Measure α) [IsFiniteMeasure R]
    {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ y, |f y| ≤ B) : Integrable f R :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)

variable {μ P Q} {v : α → ℝ} {M : Ω → ℝ}

theorem ExactBias.cauchy_identity (h : ExactBias μ P Q v M)
    (hv : ∀ x, 0 < v x) (hm : Measurable v)
    {f : α → ℝ} (hf : Measurable f) {B l : ℝ} (hl : 0 < l)
    (hB : ∀ x, |f x| ≤ B) (hs : ∀ x, f x ≠ 0 → l ≤ v x) :
    Integrable (fun ω => (∫ x, f x ∂P ω)^2 / M ω) μ ∧
    (∫ p, f p.1 * f p.2 / (v p.1 + v p.2) ∂(pairKernel P Q ∘ₘ μ)) =
      ∫ ω, (∫ x, f x ∂P ω)^2 / M ω ∂μ := by
  obtain ⟨hi,he⟩ := mean_integral (μ := μ) (P := pairKernel P Q)
    (cauchy_integrable _ hv hm hf hl hB hs)
  have hc : (fun ω => ∫ p, f p.1 * f p.2 / (v p.1 + v p.2) ∂pairKernel P Q ω)
      =ᵐ[μ] (fun ω => (∫ x, f x ∂P ω)^2 / M ω) := by
    filter_upwards [h] with ω hω
    have hci := cauchy_integrable ((P ω).prod (Q ω)) hv hm hf hl hB hs
    rw [pairKernel_apply, symPair_integral _ _ hci (cauchy_symm v f)]
    exact square_evaluation _ _ hv hm hω.1 hω.2 (bounded_integrable _ hf hB) hci
  exact ⟨hi.congr hc,he.trans (integral_congr_ae hc)⟩

theorem ExactBias.certificate (h : ExactBias μ P Q v M)
    (hv : ∀ x, 0 < v x) (hm : Measurable v)
    (hdef : ∀ φ : α → ℝ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) →
      (∫ p, φ p.1 * φ p.2 ∂(pairKernel P Q ∘ₘ μ)) ≤
        ∫ p, φ p.1 * φ p.2 ∂symPair (P ∘ₘ μ) (Q ∘ₘ μ)) :
    PairCertificate v (P ∘ₘ μ) (Q ∘ₘ μ) (pairKernel P Q ∘ₘ μ) := by
  refine ⟨mean_pair_symmetric μ P Q, mean_pair_fst μ P Q, mean_pair_snd μ P Q, hdef, ?_, ?_⟩
  · rintro f hf ⟨B,hB⟩ ⟨l,hl,hs⟩
    rw [(h.cauchy_identity hv hm hf hl hB hs).2]
    apply integral_nonneg_of_ae
    filter_upwards [h] with ω hω
    exact div_nonneg (sq_nonneg _) hω.1.le
  · intro a ha hb
    have hi : Integrable a (P ∘ₘ μ) :=
      bounded_integrable _ ha (B := 1) (fun y => by
        rw [abs_of_nonneg (hb y).1]; exact (hb y).2)
    have hi' : Integrable (pairTest v a) (pairKernel P Q ∘ₘ μ) := integrable_pairTest hv hm ha hb
    rw [(mean_integral hi').2,(mean_integral hi).2, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [h] with ω hω
    rw [pairKernel_apply, symPair_integral _ _ (integrable_pairTest hv hm ha hb)
      (fun p => g_swap (v p.1) (v p.2) (a p.1) (a p.2))]
    rw [pair_evaluation _ _ hv hm hω.1 hω.2 ha hb]

/-- Inverse size bias recovers P without any reciprocal moment assumption. -/
theorem invert_size_bias (R PiLaw : Measure α) {m : ℝ} (hm : 0 < m)
    (hv : ∀ x, 0 < v x) (hmv : Measurable v)
    (he : R.withDensity (density v) = ENNReal.ofReal m • PiLaw) :
    PiLaw.withDensity (density (fun x => (v x)⁻¹)) = ENNReal.ofReal m⁻¹ • R := by
  have hd : Measurable (density v) := hmv.ennreal_ofReal
  have hz : ∀ᵐ x ∂R, density v x ≠ 0 :=
    Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hv x)).ne'
  have ht : ∀ᵐ x ∂R, density v x ≠ ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_ne_top
  have h := withDensity_inv_same hd hz ht
  have hh : (fun x => (density v x)⁻¹) = density (fun x => (v x)⁻¹) :=
    funext fun x => (ENNReal.ofReal_inv_of_pos (hv x)).symm
  rw [he,hh,withDensity_smul_measure] at h
  conv_rhs => rw [← h]
  rw [smul_smul,ENNReal.ofReal_inv_of_pos hm,ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top, one_smul]

/-- Exact row moments and the average first moment. -/
theorem ExactBias.mean (h : ExactBias μ P Q v M)
    (hv : ∀ x, 0 < v x) (hm : Measurable v) {m : ℝ} (hm₀ : 0 < m)
    (he : (P ∘ₘ μ).withDensity (density v) = ENNReal.ofReal m • (Q ∘ₘ μ)) :
    Integrable M μ ∧ (∫ ω, M ω ∂μ) = m := by
  obtain ⟨hi,he'⟩ := size_bias_moment _ _ hv hm hm₀ he
  have hh : (fun ω => ∫ x, v x ∂P ω) =ᵐ[μ] M := by
    filter_upwards [h] with ω hω
    exact (size_bias_moment _ _ hv hm hω.1 hω.2).2
  obtain ⟨hi',hf⟩ := mean_integral hi
  exact ⟨hi'.congr hh,(integral_congr_ae hh).symm.trans (hf.symm.trans he')⟩

theorem ExactBias.constant_normalizer (h : ExactBias μ P Q v M)
    (hv : ∀ x, 0 < v x) (hm : Measurable v) {m : ℝ} (hm₀ : 0 < m)
    (he : (P ∘ₘ μ).withDensity (density v) = ENNReal.ofReal m • (Q ∘ₘ μ)) :
    ∀ᵐ ω ∂μ, M ω = m := by
  have h' : ExactBias μ Q P (fun x => (v x)⁻¹) (fun ω => (M ω)⁻¹) := by
    filter_upwards [h] with ω hω
    exact ⟨inv_pos.mpr hω.1,invert_size_bias _ _ hω.1 hv hm hω.2⟩
  obtain ⟨hi,hi'⟩ := h.mean hv hm hm₀ he
  obtain ⟨hj,hj'⟩ := h'.mean (fun x => inv_pos.mpr (hv x)) hm.inv (inv_pos.mpr hm₀)
    (invert_size_bias _ _ hm₀ hv hm he)
  exact mean_constant hm₀ (h.mono fun _ hω => hω.1) hi hj hi' hj'

theorem ExactBias.constant_observation (h : ExactBias μ P Q v M)
    (hv : ∀ x, 0 < v x) (hm : Measurable v)
    (hc : PairCertificate v (P ∘ₘ μ) (Q ∘ₘ μ) (pairKernel P Q ∘ₘ μ))
    {m : ℝ} (hm₀ : 0 < m)
    (he : (P ∘ₘ μ).withDensity (density v) = ENNReal.ofReal m • (Q ∘ₘ μ))
    {f : α → ℝ} (hf : Measurable f) {B l : ℝ} (hl : 0 < l)
    (hB : ∀ x, |f x| ≤ B) (hs : ∀ x, f x ≠ 0 → l ≤ v x) :
    ∀ᵐ ω ∂μ, (∫ x, f x ∂P ω) = ∫ x, f x ∂(P ∘ₘ μ) := by
  obtain ⟨hi,hf'⟩ := mean_integral (P := P) (μ := μ) (bounded_integrable _ hf hB)
  obtain ⟨hj,hj'⟩ := h.cauchy_identity hv hm hf hl hB hs
  have hm' := h.constant_normalizer hv hm hm₀ he
  let Z := fun ω => ∫ x, f x ∂P ω
  have hM : (fun ω => (Z ω)^2 / M ω) =ᵐ[μ] (fun ω => (Z ω)^2 / m) := by
    filter_upwards [hm'] with ω hω
    rw [hω]
  have hsq : Integrable (fun ω => (Z ω)^2) μ := by
    have hh := (hj.congr hM).mul_const m
    simpa only [div_mul_cancel₀ _ hm₀.ne'] using hh
  have hq := laplace_preserves_positivity _ _ hc.defect hv hm hf hl hB hs
  have hci := cauchy_integrable ((P ∘ₘ μ).prod (Q ∘ₘ μ)) hv hm hf hl hB hs
  rw [hj', integral_congr_ae hM, integral_div,
    symPair_integral _ _ hci (cauchy_symm v f),
    square_evaluation _ _ hv hm hm₀ he (bounded_integrable _ hf hB) hci] at hq
  exact observable_constant hi hsq hf'.symm ((div_le_div_iff_of_pos_right hm₀).mp hq)

end LSV.Rigidity
