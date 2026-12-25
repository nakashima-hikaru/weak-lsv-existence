/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
The auxiliary rigidity argument: collapse of a single Young row, including equality of
random laws outside one null set. The argument uses the countable
generation of the level space only in the last kernel-uniqueness step.
-/
module

public import Lane_Rigidity.YoungRow
public import Mathlib.Probability.Kernel.CompProdEqIff

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Rigidity
variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P Q : Kernel Ω α} [IsMarkovKernel P] [IsMarkovKernel Q]
  {v : α → ℝ} {M : Ω → ℝ}

/-- Remove the lower-level restriction separately for every measurable
set. The null set at this point may still depend on s. -/
theorem ExactBias.constant_mass (h : ExactBias μ P Q v M)
    (hv : ∀ x, 0 < v x) (hm : Measurable v)
    (hc : PairCertificate v (P ∘ₘ μ) (Q ∘ₘ μ) (pairKernel P Q ∘ₘ μ))
    {m : ℝ} (hm₀ : 0 < m)
    (he : (P ∘ₘ μ).withDensity (density v) = ENNReal.ofReal m • (Q ∘ₘ μ))
    (s : Set α) (hs : MeasurableSet s) :
    ∀ᵐ ω ∂μ, (P ω) s = (P ∘ₘ μ) s := by
  classical
  let t := fun n : ℕ => s ∩ {x | 1/((n:ℝ)+1) ≤ v x}
  have htm (n : ℕ) : MeasurableSet (t n) :=
    hs.inter (measurableSet_le measurable_const hm)
  have hmono : Monotone t := by
    intro i j hij x hx
    exact ⟨hx.1,(one_div_le_one_div_of_le (by positivity : 0 < (i:ℝ)+1)
      (add_le_add_left (Nat.cast_le.mpr hij) 1)).trans hx.2⟩
  have hcover : (⋃ n, t n) = s := by
    ext x
    simp only [mem_iUnion]
    refine ⟨fun ⟨_,hx⟩ => hx.1, fun hx => ?_⟩
    obtain ⟨n,hn⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (hv x))).exists
    exact ⟨n,hx,le_of_lt hn⟩
  have ht (n : ℕ) : ∀ᵐ ω ∂μ, P ω (t n) = (P ∘ₘ μ) (t n) := by
    let f : α → ℝ := (t n).indicator 1
    have hf : Measurable f := measurable_const.indicator (htm n)
    have hb (x : α) : |f x| ≤ 1 := by
      by_cases hx : x ∈ t n <;> simp [f,hx]
    have hl (x : α) (hx : f x ≠ 0) : 1/((n:ℝ)+1) ≤ v x := by
      have hmem : x ∈ t n := by
        by_contra hn
        exact hx (indicator_of_notMem hn _)
      exact hmem.2
    have hobs := h.constant_observation hv hm hc hm₀ he hf
      (by positivity : 0 < 1/((n:ℝ)+1)) hb hl
    filter_upwards [hobs] with ω hω
    unfold f at hω
    rw [integral_indicator_one (htm n),integral_indicator_one (htm n)] at hω
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hω
  filter_upwards [ae_all_iff.mpr ht] with ω hω
  rw [← hcover,hmono.measure_iUnion,hmono.measure_iUnion]
  exact iSup_congr hω

/-- Equality of kernels via their law on the product, so that one need
not intersect uncountably many almost-everywhere statements. -/
theorem kernel_constant [MeasurableSpace.CountablyGenerated α]
    {R : Measure α} [IsProbabilityMeasure R]
    (h : ∀ s : Set α, MeasurableSet s → ∀ᵐ ω ∂μ, P ω s = R s) :
    ∀ᵐ ω ∂μ, P ω = R := by
  have he : μ ⊗ₘ P = μ ⊗ₘ Kernel.const Ω R := by
    apply Measure.ext_prod
    intro s t hs ht
    rw [Measure.compProd_apply_prod hs ht,Measure.compProd_apply_prod hs ht]
    exact lintegral_congr_ae (ae_restrict_of_ae (h t ht))
  exact Kernel.ae_eq_of_compProd_eq he

/-- The entire single-row consequence of the auxiliary rigidity argument. The only inputs are
exact size bias a.s., positivity and measurability of v, and the one-sided
inequality for bounded real Borel tests. The construction of such a row
from weak-* convergence is a separate compactness argument. -/
theorem collapse [MeasurableSpace.CountablyGenerated α] (h : ExactBias μ P Q v M)
    (hv : ∀ x, 0 < v x) (hm : Measurable v)
    (hdef : ∀ φ : α → ℝ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) →
      (∫ p, φ p.1 * φ p.2 ∂(pairKernel P Q ∘ₘ μ)) ≤
        ∫ p, φ p.1 * φ p.2 ∂symPair (P ∘ₘ μ) (Q ∘ₘ μ)) :
    ∃ m : ℝ, 0 < m ∧ (∫⁻ x, density v x ∂(P ∘ₘ μ)) = ENNReal.ofReal m ∧
      (P ∘ₘ μ).withDensity (density v) = ENNReal.ofReal m • (Q ∘ₘ μ) ∧
      ∀ᵐ ω ∂μ, P ω = (P ∘ₘ μ) ∧ Q ω = (Q ∘ₘ μ) ∧ M ω = m := by
  have hc := h.certificate hv hm hdef
  obtain ⟨m,hm₀,hint,he⟩ := hc.size_bias hv hm
  refine ⟨m,hm₀,hint,he,?_⟩
  have hp := kernel_constant (h.constant_mass hv hm hc hm₀ he)
  have hn := h.constant_normalizer hv hm hm₀ he
  filter_upwards [h,hp,hn] with ω hb hω hM
  refine ⟨hω,?_,hM⟩
  have hq := hb.2
  rw [hω,hM,he] at hq
  have hc' := congrArg (fun R : Measure α => (ENNReal.ofReal m)⁻¹ • R) hq
  simpa only [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hm₀).ne'
    ENNReal.ofReal_ne_top,one_smul] using hc'.symm

end LSV.Rigidity
