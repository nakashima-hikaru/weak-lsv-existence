module

public import Lane_Product.CenteredErrors

@[expose] public section

/-!
# Section 8, passage to the product inequality of Theorem 4.1.

Weak-star limits are taken on further subsequences, separately for
each fixed coarse level and each fixed continuous test of the factor.
There is no diagonal assumption across factor tests or levels.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace LSV.ProductMeasure

/-- A subsequence version of the scalar upper bound. -/
theorem eventual_upper_of_subseq {A : ℕ → ℝ} {b : ℝ}
    (h : ∀ u : ℕ → ℕ, StrictMono u → ∃ (v : ℕ → ℕ) (c : ℝ),
      StrictMono v ∧ c ≤ b ∧ Tendsto (fun j => A (u (v j))) atTop (𝓝 c))
    {a : ℝ} (ha : b < a) : ∀ᶠ j in atTop, A j < a := by
  by_contra h₀
  obtain ⟨u,hu,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h₀)
  obtain ⟨v,c,_,hcb,hlim⟩ := h u hu
  obtain ⟨j,hj⟩ := (hlim.eventually (gt_mem_nhds (hcb.trans_lt ha))).exists
  exact hbad (v j) hj

variable {α : Type*} [MeasurableSpace α] {Λ : Measure α}

/-- Weak-star convergence tested against integrable functions. -/
def RowWeakStar (Λ : Measure α) (a : ℕ → α → ℝ) (b : α → ℝ) : Prop :=
  ∀ ζ : α → ℝ, Integrable ζ Λ →
    Tendsto (fun j => ∫ x, ζ x * a j x ∂Λ) atTop (𝓝 (∫ x, ζ x * b x ∂Λ))

/-- A fixed coarse level. Only p and the product need a further extraction. -/
def PairedLimits (Λ : Measure α) (rj pj : ℕ → α → ℝ) (r : α → ℝ) : Prop :=
  ∀ u : ℕ → ℕ, StrictMono u →
    ∃ (v : ℕ → ℕ) (p χ : α → ℝ), StrictMono v ∧ UnitRow p ∧ UnitRow χ ∧
      RowWeakStar Λ (fun j => pj (u (v j))) p ∧
      RowWeakStar Λ (fun j x => rj (u (v j)) x * pj (u (v j)) x) χ ∧
      (∀ᵐ x ∂Λ, χ x ≤ r x * p x)

variable {rj pj : ℕ → α → ℝ} {r ζ : α → ℝ}

/-- The centered integral at a fixed coarse level, for all L¹ tests. -/
theorem coarse_centered (hr : UnitRow r) (hs : PairedLimits Λ rj pj r)
    (hζ : Integrable ζ Λ) (hζ₀ : ∀ᵐ x ∂Λ, 0 ≤ ζ x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, (∫ x, ζ x * (rj j x * pj j x) ∂Λ) -
      (∫ x, (ζ x * r x) * pj j x ∂Λ) < ε := by
  refine eventual_upper_of_subseq (b := 0) ?_ he
  intro u hu
  obtain ⟨v,p,χ,hv,hp,hc,hp₀,hc₀,hcmp⟩ := hs u hu
  refine ⟨v,_,hv,?_, (hc₀ _ hζ).sub (hp₀ _ (hr.mul_right hζ))⟩
  apply sub_nonpos.mpr
  apply integral_mono_ae (hc.mul_right hζ) (hp.mul_right (hr.mul_right hζ))
  filter_upwards [hζ₀,hcmp] with x h₁ h₂
  exact (mul_le_mul_of_nonneg_left h₂ h₁).trans_eq (mul_assoc _ _ _).symm

/-- Uniform-in-j cost after selecting a sufficiently fine coarse level. -/
def CoarseApprox (Λ : Measure α) (Rj Pj : ℕ → α → ℝ) (R : α → ℝ)
    (Rco Pco : ℕ → ℕ → α → ℝ) (rco : ℕ → α → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ᶠ j in atTop,
    (∫ x, rowError (Rj j) (Rco n j) (Pj j) (Pco n j) R (rco n) x ∂Λ) ≤ δ

variable {Rj Pj : ℕ → α → ℝ} {R P : α → ℝ}
  {Rco Pco : ℕ → ℕ → α → ℝ} {rco : ℕ → α → ℝ}

/-- Scope of the extraction: n is selected after the desired tolerance,
before the subsequence for the coarse-level limsup. -/
theorem product_eventual [IsFiniteMeasure Λ]
    (hRj : ∀ j, UnitRow (Rj j)) (hPj : ∀ j, UnitRow (Pj j))
    (hR : UnitRow R) (hRc : ∀ n j, UnitRow (Rco n j))
    (hPc : ∀ n j, UnitRow (Pco n j)) (hrc : ∀ n, UnitRow (rco n))
    (hW : RowWeakStar Λ Pj P)
    (hA : CoarseApprox Λ Rj Pj R Rco Pco rco)
    (hS : ∀ n, PairedLimits Λ (Rco n) (Pco n) (rco n))
    (hζ : Integrable ζ Λ) (hζ₀ : ∀ᵐ x ∂Λ, 0 ≤ ζ x)
    {b : ℝ} (hb : (∫ x, ζ x * (R x * P x) ∂Λ) < b) :
    ∀ᶠ j in atTop, (∫ x, ζ x * (Rj j x * Pj j x) ∂Λ) < b := by
  let B := ∫ x, ζ x * (R x * P x) ∂Λ
  let ε := (b - B) / 4
  have he : 0 < ε := div_pos (sub_pos.mpr hb) (by norm_num)
  obtain ⟨K,hK,hT⟩ := testTail_small hζ he
  obtain ⟨n,hn⟩ := hA (ε/K) (div_pos he hK)
  have hsub : Tendsto (fun j => ∫ x, (ζ x * R x) * Pj j x ∂Λ) atTop (𝓝 B) := by
    have hh := hW _ (hR.mul_right hζ)
    simpa only [mul_assoc, B] using hh
  filter_upwards [hn, coarse_centered (hrc n) (hS n) hζ hζ₀ he,
    hsub.eventually (gt_mem_nhds (lt_add_of_pos_right B he))] with j hj hc hl
  have he' := (le_div_iff₀' hK).mp hj
  have ho := centered_integral hζ hζ₀ (hRj j) (hRc n j) (hPj j)
    (hPc n j) hR (hrc n) K
  have hε : b = B + 4 * ε := by unfold ε; ring
  change (∫ x, ζ x * R x * Pj j x ∂Λ) < B + ε at hl
  linarith only [ho, he', hc, hl, hT, hε]

/-- Product inequality (the last line in the hypotheses of Theorem 4.1). -/
theorem product_limsup [IsFiniteMeasure Λ]
    (hRj : ∀ j, UnitRow (Rj j)) (hPj : ∀ j, UnitRow (Pj j))
    (hR : UnitRow R) (hRc : ∀ n j, UnitRow (Rco n j))
    (hPc : ∀ n j, UnitRow (Pco n j)) (hrc : ∀ n, UnitRow (rco n))
    (hW : RowWeakStar Λ Pj P)
    (hA : CoarseApprox Λ Rj Pj R Rco Pco rco)
    (hS : ∀ n, PairedLimits Λ (Rco n) (Pco n) (rco n))
    (ζ : α → ℝ) (hζ : Integrable ζ Λ) (hζ₀ : ∀ᵐ x ∂Λ, 0 ≤ ζ x) :
    limsup (fun j => ∫ x, ζ x * (Rj j x * Pj j x) ∂Λ) atTop ≤
      ∫ x, ζ x * (R x * P x) ∂Λ := by
  let A (j : ℕ) := ∫ x, ζ x * (Rj j x * Pj j x) ∂Λ
  have hl : ∀ j, 0 ≤ A j := by
    intro j
    exact integral_nonneg_of_ae (hζ₀.mono fun x hx =>
      mul_nonneg hx (((hRj j).mul (hPj j)).bound x).1)
  have hu : ∀ j, A j ≤ ∫ x, ζ x ∂Λ := by
    intro j
    apply integral_mono_ae (((hRj j).mul (hPj j)).mul_right hζ) hζ
    filter_upwards [hζ₀] with x hx
    exact (mul_le_mul_of_nonneg_left (((hRj j).mul (hPj j)).bound x).2 hx).trans_eq (mul_one _)
  apply (limsup_le_iff (isCoboundedUnder_le_of_le atTop hl)
    ⟨∫ x, ζ x ∂Λ, show ∀ᶠ j in atTop, A j ≤ (∫ x, ζ x ∂Λ) from .of_forall hu⟩).mpr
  intro b hb
  exact product_eventual hRj hPj hR hRc hPc hrc hW hA hS hζ hζ₀ hb

end LSV.ProductMeasure
