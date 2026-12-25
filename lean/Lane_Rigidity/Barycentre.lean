/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
The auxiliary rigidity argument, first barycentric conclusion. For this file S and L are twice
the paper's measures. The factor of two is canceled only after integrating
a symmetric test. This avoids division of possibly infinite masses.
-/
module

public import Lane_Rigidity.PositiveKernel
public import Lane_Rigidity.PairEvaluation

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace LSV.Rigidity
variable {α : Type*} [MeasurableSpace α]

def symPair (P Q : Measure α) : Measure (α × α) := P.prod Q + Q.prod P

instance finite_symPair (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    IsFiniteMeasure (symPair P Q) := by unfold symPair; infer_instance

theorem symPair_symmetric (P Q : Measure α) [SFinite P] [SFinite Q] :
    SymmetricCells (symPair P Q) := by
  intro s t _ _
  simp only [symPair,add_apply,Measure.prod_prod]
  rw [mul_comm (P s), mul_comm (Q s), add_comm]

theorem symPair_fst (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (symPair P Q).fst = P+Q := by
  rw [symPair,Measure.fst_add,Measure.fst_prod,Measure.fst_prod]

theorem symPair_snd (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (symPair P Q).snd = P+Q := by
  rw [symPair,Measure.snd_add,Measure.snd_prod,Measure.snd_prod,add_comm]

theorem symPair_integral (P Q : Measure α) [SFinite P] [SFinite Q] {f : α × α → ℝ}
    (hi : Integrable f (P.prod Q)) (hs : ∀ p, f p.swap = f p) :
    (∫ p, f p ∂symPair P Q) = 2 * ∫ p, f p ∂P.prod Q := by
  have hi' : Integrable f (Q.prod P) := hi.swap.congr (Eventually.of_forall hs)
  have he : (∫ p, f p ∂Q.prod P) = ∫ p, f p ∂P.prod Q := by
    rw [← integral_prod_swap f (μ := P) (ν := Q)]
    exact integral_congr_ae (Eventually.of_forall fun p => (hs p).symm)
  rw [symPair,integral_add_measure hi hi',he,two_mul]

theorem pair_plus_kernel (μ : Measure (α × α)) [IsFiniteMeasure μ]
    {v a : α → ℝ} (hv : ∀ x, 0 < v x) (hm : Measurable v)
    (ha : Measurable a) (hb : ∀ x, 0 ≤ a x ∧ a x ≤ 1) :
    (∫ p, pairTest v a p ∂μ) + (∫ p, kernel v a p ∂μ) =
      (∫ x, a x ∂μ.fst) + ∫ x, a x ∂μ.snd := by
  have hi := integrable_pairTest (μ := μ) hv hm ha hb
  have hk : Integrable (kernel v a) μ := by
    apply Integrable.of_bound (kernel_measurable hm ha).aestronglyMeasurable 1
    refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (kernel_bound hv hb p).1]
    exact (kernel_bound hv hb p).2
  have haux {f : α × α → α} (hf : Measurable f) :
      Integrable (fun p => a (f p)) μ := by
    apply Integrable.of_bound (ha.comp hf).aestronglyMeasurable 1
    refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs,Function.comp_apply,abs_of_nonneg (hb _).1]
    exact (hb _).2
  change _ = (∫ x, a x ∂μ.map Prod.fst) + ∫ x, a x ∂μ.map Prod.snd
  rw [← integral_add hi hk,integral_map measurable_fst.aemeasurable ha.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable ha.aestronglyMeasurable,
    ← integral_add (haux measurable_fst) (haux measurable_snd)]
  exact integral_congr_ae (Eventually.of_forall fun p => g_add_K (hv p.1) (hv p.2) _ _)

/-- A deterministic certificate produced by the Young-measure step:
L has the two correct marginals and the three tested identities or
inequalities. No absolute continuity relative to a product is stipulated. -/
structure PairCertificate (v : α → ℝ) (R PiLaw : Measure α) (L : Measure (α × α)) : Prop where
  symmetric : SymmetricCells L
  first : L.fst = R+PiLaw
  second : L.snd = R+PiLaw
  defect : ∀ φ : α → ℝ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) →
    (∫ p, φ p.1 * φ p.2 ∂L) ≤ (∫ p, φ p.1 * φ p.2 ∂symPair R PiLaw)
  cauchy : ∀ f : α → ℝ, Measurable f → (∃ B, ∀ x, |f x| ≤ B) →
    (∃ l : ℝ, 0 < l ∧ ∀ x, f x ≠ 0 → l ≤ v x) →
    0 ≤ ∫ p, f p.1 * f p.2 / (v p.1 + v p.2) ∂L
  pair : ∀ a : α → ℝ, Measurable a → (∀ x, 0 ≤ a x ∧ a x ≤ 1) →
    (∫ p, pairTest v a p ∂L) = 2 * ∫ x, a x ∂R

omit [MeasurableSpace α] in
theorem cauchy_symm (v f : α → ℝ) (p : α × α) :
    (f p.swap.1 * f p.swap.2 / (v p.swap.1 + v p.swap.2)) =
    (f p.1 * f p.2 / (v p.1 + v p.2)) := by
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [mul_comm,add_comm]

/-- The Cauchy kernel has positive quadratic form also on the product
of the two barycentres. -/
theorem PairCertificate.cauchy_product {R PiLaw : Measure α} [IsProbabilityMeasure R]
    [IsProbabilityMeasure PiLaw] {L : Measure (α × α)} [IsFiniteMeasure L]
    {v : α → ℝ} (h : PairCertificate v R PiLaw L) (hv : ∀ x, 0 < v x) (hm : Measurable v)
    (f : α → ℝ) (hf : Measurable f) (hb : ∃ B, ∀ x, |f x| ≤ B)
    (hs : ∃ l : ℝ, 0 < l ∧ ∀ x, f x ≠ 0 → l ≤ v x) :
    0 ≤ ∫ p, f p.1 * f p.2 / (v p.1 + v p.2) ∂R.prod PiLaw := by
  have hc := h.cauchy f hf hb hs
  obtain ⟨B,hB⟩ := hb
  obtain ⟨l,hl,hs⟩ := hs
  have he := laplace_preserves_positivity _ _ h.defect hv hm hf hl hB hs
  rw [symPair_integral R PiLaw (cauchy_integrable _ hv hm hf hl hB hs) (cauchy_symm v f)] at he
  linarith

/-- the auxiliary rigidity argument up to and including (4.3). This implication requires only
the deterministic pair certificate, and in particular no R-moment bound. -/
theorem PairCertificate.size_bias {R PiLaw : Measure α} [IsProbabilityMeasure R]
    [IsProbabilityMeasure PiLaw] {L : Measure (α × α)} [IsFiniteMeasure L]
    {v : α → ℝ} (h : PairCertificate v R PiLaw L) (hv : ∀ x, 0 < v x) (hm : Measurable v) :
    ∃ m : ℝ, 0 < m ∧ (∫⁻ y, density v y ∂R) = ENNReal.ofReal m ∧
      R.withDensity (density v) = ENNReal.ofReal m • PiLaw := by
  have : SigmaFinite (R.withDensity (density v)) := SigmaFinite.withDensity_ofReal v
  apply size_bias_of_rn_test R PiLaw hv hm
  intro a ha hb hR hPiLaw
  have hk := kernel_psd _ R PiLaw hv hm ha hb hR hPiLaw (h.cauchy_product hv hm)
  have hg := singular_pairing (R+PiLaw) (symPair R PiLaw) L (symPair_symmetric R PiLaw) h.symmetric
    (by rw [symPair_fst]) (by rw [symPair_snd]) (by rw [h.first]) (by rw [h.second])
    hv hb hm ha h.defect hk
  have h₁ := pair_plus_kernel (symPair R PiLaw) hv hm ha hb
  have h₂ := pair_plus_kernel L hv hm ha hb
  rw [symPair_fst,symPair_snd,
    symPair_integral R PiLaw (integrable_pairTest hv hm ha hb)
      (fun p => g_swap (v p.1) (v p.2) (a p.1) (a p.2))] at h₁
  rw [h.first,h.second,h.pair a ha hb] at h₂
  linarith

end LSV.Rigidity
