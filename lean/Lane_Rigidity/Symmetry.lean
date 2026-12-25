/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
The auxiliary rigidity argument, the σ-finite-measure part of (4.3), and the final two
zero-defect arguments. No finiteness of τ is assumed.
-/
module

public import Lane_Rigidity.Pair
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace LSV.Rigidity

variable {α : Type*} [MeasurableSpace α]

/-- An integrable antisymmetric-test residual whose symmetrization is
nonnegative and whose integral is nonpositive must symmetrize to zero. -/
theorem symmetrize {τ : Measure α} [SFinite τ] {f : α × α → ℝ}
    (hi : Integrable f (τ.prod τ))
    (hp : ∀ p, 0 ≤ f p + f p.swap) (hle : (∫ p, f p ∂τ.prod τ) ≤ 0) :
    ∀ᵐ p ∂τ.prod τ, f p + f p.swap = 0 := by
  have hfi : Integrable (fun p => f p + f p.swap) (τ.prod τ) := hi.add hi.swap
  have hnn : 0 ≤ᵐ[τ.prod τ] (fun p => f p + f p.swap) := Eventually.of_forall hp
  have he : (∫ p, f p + f p.swap ∂τ.prod τ) = 0 := by
    apply le_antisymm _ (integral_nonneg hp)
    rw [integral_add (g := fun x : α × α => f x.swap) hi hi.swap, integral_prod_swap f]
    exact add_nonpos hle hle
  exact (integral_eq_zero_iff_of_nonneg_ae hnn hfi).mp he

/-- The equality conclusion of (4.3). The product of two σ-finite
measures suffices; in particular there is no first-moment condition. -/
theorem constant_density {τ : Measure α} [SFinite τ] (hτ : τ ≠ 0)
    (v a : α → ℝ) (hv : ∀ y, 0 < v y)
    (hi : Integrable (fun p : α × α =>
      oriented (v p.1) (v p.2) (a p.1) (a p.2)) (τ.prod τ))
    (hle : (∫ p : α × α, oriented (v p.1) (v p.2) (a p.1) (a p.2) ∂τ.prod τ) ≤ 0) :
    ∃ k : ℝ, ∀ᵐ y ∂τ, a y = k := by
  have hs := symmetrize hi (fun p => eq_4_3_nonneg (hv p.1) (hv p.2) _ _) hle
  have ha : ∀ᵐ p ∂τ.prod τ, a p.1 = a p.2 := by
    filter_upwards [hs] with p h
    exact (eq_4_3_eq_zero_iff (hv p.1) (hv p.2) _ _).mp h
  have : NeBot (ae τ) := ae_neBot.mpr hτ
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod ha).exists
  exact ⟨a x, hx.mono (fun _ h => h.symm)⟩

/-- Equality of the first and reciprocal moments with the corresponding
moments of a point mass forces a positive random variable to be constant. -/
theorem mean_constant {μ : Measure α} [IsProbabilityMeasure μ] {m : ℝ}
    (_hm : 0 < m) {M : α → ℝ} (hp : ∀ᵐ x ∂μ, 0 < M x)
    (hi : Integrable M μ) (hj : Integrable (fun x => (M x)⁻¹) μ)
    (he : (∫ x, M x ∂μ) = m) (hf : (∫ x, (M x)⁻¹ ∂μ) = m⁻¹) :
    ∀ᵐ x ∂μ, M x = m := by
  let f := fun x => M x - 2*m + m^2 * (M x)⁻¹
  have hc := integrable_const (μ := μ) (2*m)
  have hh : Integrable f μ := (hi.sub hc).add (hj.const_mul (m^2))
  have eqdef : ∀ᵐ x ∂μ, f x = (M x - m)^2 / M x := by
    filter_upwards [hp] with x hx
    simpa only [f, div_eq_mul_inv] using (mean_defect hx m).symm
  have hn : 0 ≤ᵐ[μ] f := by
    filter_upwards [hp, eqdef] with x hx h
    change 0 ≤ f x
    rw [h]
    exact div_nonneg (sq_nonneg _) hx.le
  have hz : (∫ x, f x ∂μ) = 0 := by
    unfold f
    rw [integral_add (f := fun x => M x - 2*m) (hi.sub hc) (hj.const_mul (m^2)), integral_sub hi hc,
      integral_const_mul (m^2), he, hf, integral_const]
    simp only [probReal_univ, one_smul]
    field_simp
    ring
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hn hh).mp hz
  filter_upwards [hzero, hp, eqdef] with x hx hy hd
  change f x = 0 at hx
  rw [hd, div_eq_zero_iff] at hx
  simpa [hy.ne', sub_eq_zero] using hx

/-- Last variance step of the auxiliary rigidity argument, applied to each bounded test P(f). -/
theorem observable_constant {μ : Measure α} [IsProbabilityMeasure μ] {r : ℝ}
    {Z : α → ℝ} (hi : Integrable Z μ) (hj : Integrable (fun x => (Z x)^2) μ)
    (he : (∫ x, Z x ∂μ) = r) (hf : (∫ x, (Z x)^2 ∂μ) ≤ r^2) :
    ∀ᵐ x ∂μ, Z x = r := by
  let f := fun x => (Z x)^2 - 2*r*Z x + r^2
  have hc := integrable_const (μ := μ) (r^2)
  have hh : Integrable f μ := (hj.sub (hi.const_mul (2*r))).add hc
  have hd (x : α) : f x = (Z x - r)^2 := by unfold f; ring
  have hn (x : α) : 0 ≤ f x := (hd x).symm ▸ sq_nonneg (Z x - r)
  have hz : (∫ x, f x ∂μ) = 0 := by
    apply le_antisymm _ (integral_nonneg hn)
    unfold f
    rw [integral_add (f := fun x => Z x ^ 2 - 2*r*Z x) (hj.sub (hi.const_mul (2*r))) hc, integral_sub hj (hi.const_mul (2*r)),
      integral_const_mul, he, integral_const, probReal_univ, one_smul]
    linarith
  have hzero := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hn) hh).mp hz
  filter_upwards [hzero] with x hx
  change f x = 0 at hx
  rw [hd] at hx
  simpa [sub_eq_zero] using hx

end LSV.Rigidity
