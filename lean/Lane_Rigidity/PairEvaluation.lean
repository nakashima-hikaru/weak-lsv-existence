/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
The auxiliary rigidity argument: exact evaluations on the random pair before averaging over
the Young measure. These use only row-level integrability; no uniform lower
bound on M and no finite moment of its barycentre are needed.
-/
module

public import Lane_Rigidity.Rows

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace LSV.Rigidity

variable {α : Type*} [MeasurableSpace α]

theorem integral_of_symmetrized {P : Measure α} [SFinite P]
    {f g : α × α → ℝ} (hf : Integrable f (P.prod P)) (hg : Integrable g (P.prod P))
    (h : ∀ p, f p + f p.swap = g p + g p.swap) :
    (∫ p, f p ∂P.prod P) = ∫ p, g p ∂P.prod P := by
  have he : (∫ p, f p + f p.swap ∂P.prod P) = (∫ p, g p + g p.swap ∂P.prod P) :=
    integral_congr_ae (Eventually.of_forall h)
  erw [integral_add hf hf.swap, integral_add hg hg.swap,
    integral_prod_swap f, integral_prod_swap g] at he
  linarith

/-- The finite moment follows from the measure identity, rather than
being a separate integrability assumption. -/
theorem size_bias_moment (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {v : α → ℝ} (hv : ∀ y, 0 < v y) (hm : Measurable v) {M : ℝ} (hM : 0 < M)
    (hb : P.withDensity (density v) = ENNReal.ofReal M • Q) :
    Integrable v P ∧ (∫ x, v x ∂P) = M := by
  have he := congrArg (fun ν : Measure α => ν Set.univ) hb
  have hh : (∫⁻ x, ENNReal.ofReal (v x) ∂P) = ENNReal.ofReal M := by
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      smul_apply, smul_eq_mul, measure_univ, mul_one, density] using he
  have hn : 0 ≤ᵐ[P] v := Eventually.of_forall (fun x => (hv x).le)
  refine ⟨⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr
    (by rw [hh]; exact ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable,
    hh, ENNReal.toReal_ofReal hM.le]

/-- Change of measure in the second coordinate of the product. -/
theorem pair_change (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {v : α → ℝ} (hv : ∀ y, 0 < v y) (hm : Measurable v) {M : ℝ} (hM : 0 < M)
    (hb : P.withDensity (density v) = ENNReal.ofReal M • Q)
    {F : α × α → ℝ} (hi : Integrable F (P.prod Q)) :
    Integrable (fun p => v p.2 * F p) (P.prod P) ∧
    (∫ p, v p.2 * F p ∂P.prod P) = M * ∫ p, F p ∂P.prod Q := by
  have hm' : Measurable (density v) := hm.ennreal_ofReal
  let D := fun p : α × α => density v p.2
  have hd : Measurable D := hm'.comp measurable_snd
  have hdt : ∀ᵐ p ∂P.prod P, D p < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hchange : (P.prod P).withDensity D = ENNReal.ofReal M • P.prod Q := by
    unfold D
    rw [← prod_withDensity_right hm', hb, Measure.prod_smul_right]
  have hi' : Integrable F ((P.prod P).withDensity D) := by
    rw [hchange]
    exact hi.smul_measure ENNReal.ofReal_ne_top
  have he := integral_withDensity_eq_integral_toReal_smul hd hdt F
  rw [integrable_withDensity_iff_integrable_smul' hd hdt] at hi'
  rw [hchange, integral_smul_measure, ENNReal.toReal_ofReal hM.le] at he
  have he' (p : α × α) : (D p).toReal = v p.2 := ENNReal.toReal_ofReal (hv _).le
  simp_rw [he', smul_eq_mul] at hi' he
  exact ⟨hi', he.symm⟩

/-- The key relation (P ⊗ Q)(gₐ) = P(a) on one random row. -/
theorem pair_evaluation (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {v : α → ℝ} (hv : ∀ y, 0 < v y) (hm : Measurable v) {M : ℝ} (hM : 0 < M)
    (hb : P.withDensity (density v) = ENNReal.ofReal M • Q)
    {a : α → ℝ} (ha : Measurable a) (hbound : ∀ y, 0 ≤ a y ∧ a y ≤ 1) :
    (∫ p, pairTest v a p ∂P.prod Q) = ∫ x, a x ∂P := by
  obtain ⟨hi,he⟩ := pair_change P Q hv hm hM hb (integrable_pairTest hv hm ha hbound)
  obtain ⟨hi',he'⟩ := size_bias_moment P Q hv hm hM hb
  have ha' : Integrable a P := Integrable.of_bound ha.aestronglyMeasurable 1
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbound y).1]
      exact (hbound y).2)
  have hs := integral_of_symmetrized hi (ha'.mul_prod hi') (fun p => by
    change v p.2 * g (v p.1) (v p.2) (a p.1) (a p.2) +
      v p.1 * g (v p.2) (v p.1) (a p.2) (a p.1) =
      a p.1 * v p.2 + a p.2 * v p.1
    rw [paired_size_bias (hv p.1) (hv p.2)]
    ring)
  rw [he, integral_prod_mul, he', mul_comm _ M] at hs
  exact mul_left_cancel₀ hM.ne' hs

/-- Evaluation of 2(P ⊗ Q)/(y+z) on a square. -/
theorem square_evaluation (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {v : α → ℝ} (hv : ∀ y, 0 < v y) (hm : Measurable v) {M : ℝ} (hM : 0 < M)
    (hb : P.withDensity (density v) = ENNReal.ofReal M • Q)
    {f : α → ℝ} (hf : Integrable f P)
    (hi : Integrable (fun p => f p.1 * f p.2 / (v p.1 + v p.2)) (P.prod Q)) :
    2 * (∫ p, f p.1 * f p.2 / (v p.1 + v p.2) ∂P.prod Q) =
      (∫ x, f x ∂P)^2 / M := by
  obtain ⟨hi',he⟩ := pair_change P Q hv hm hM hb hi
  have hs := integral_of_symmetrized hi' ((hf.mul_prod hf).const_mul (1/2 : ℝ)) (fun p => by
    change v p.2 * (f p.1 * f p.2 / (v p.1 + v p.2)) +
      v p.1 * (f p.2 * f p.1 / (v p.2 + v p.1)) =
      1/2 * (f p.1 * f p.2) + 1/2 * (f p.2 * f p.1)
    have hp := add_pos (hv p.1) (hv p.2)
    rw [add_comm (v p.2) (v p.1)]
    field_simp
    ring)
  rw [he, integral_const_mul, integral_prod_mul] at hs
  rw [eq_div_iff hM.ne']
  linarith

end LSV.Rigidity
