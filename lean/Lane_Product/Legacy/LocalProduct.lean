/- Forward-window auxiliary proof.
   Its use in the main proof is restricted to the upper bound for the narrowly continuous
   cumulative functions in §8, not to the full Radon assertion in §3. -/
/-
§3.1 in the form used in both branches of Lemma 3.2. The equations are
integrated on arbitrary interior time intervals; only one-sided
information is required. The proof uses no time differentiability of
the primitive, no positivity of V and no absolute continuity of ν.
-/
module

public import Lane_Product.Legacy.Affine

@[expose] public section

noncomputable section
open MeasureTheory Set Metric
namespace LSV.ProductMeasure.Forward
open Smoothing

def Tested (S g V b : Point → ℝ) (ν : Measure Point) (I J : Set ℝ) :=
  ∀ (p : Point) (s h : ℝ), p.1 < s → Icc p.1 s ⊆ I → 0 < h →
    Icc (p.2-h) (p.2+h) ⊆ J →
    PrimitiveTest S V b p s h ∧ ProductTest S g V b p s h ∧ DerivativeTest S ν p s h

variable {S g V b N : Point → ℝ} {ν ξ : Measure Point} {p : Point} {I J : Set ℝ}

theorem Tested.local_forms (he : Tested S g V b ν I J) (hs : Cumulative S)
    (iv : Integrable V) (ib : Integrable b)
    (hi : IsOpen I) (hj : IsOpen J) (hp : p ∈ I ×ˢ J) :
    ∃ r : ℝ, 0 < r ∧ ∀ α : ℝ, 0 < α → α < r →
      Shifted S V b p α ∧ Centered S g V b ν p α := by
  obtain ⟨a,ha,hI⟩ := Metric.isOpen_iff.mp hi _ hp.1
  obtain ⟨d,hd,hJ⟩ := Metric.isOpen_iff.mp hj _ hp.2
  refine ⟨min 1 (min a (d/3)),by positivity,?_⟩
  intro h hh hr
  obtain ⟨h₁,h₂,h₃⟩ : h < 1 ∧ h < a ∧ h < d/3 := by simpa [lt_min_iff] using hr
  have hu (s : ℝ) (hx : s ≤ finish p h) : Icc p.1 s ⊆ I := by
    intro x hx'
    apply hI
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx'.1)]
    unfold finish at hx
    nlinarith [hx'.2]
  have hw (u : ℝ) (hx : |u-p.2| ≤ 2*h) : Icc (u-h) (u+h) ⊆ J := by
    intro x hx'
    apply hJ
    rw [Metric.mem_ball,Real.dist_eq]
    have hw : |x-u| ≤ h := abs_le.mpr ⟨by linarith [hx'.1],by linarith [hx'.2]⟩
    linarith [abs_sub_le x u p.2]
  have hf : p.1 < finish p h := lt_add_of_pos_right _ (sq_pos_of_pos hh)
  obtain ⟨h₀,hg,hx⟩ := he p (finish p h) h hf (hu _ le_rfl) hh
    (hw _ (by rw [sub_self,abs_zero]; positivity))
  exact ⟨shifted_of_primitive hh iv ib
    (fun u hq s hr => (he (p.1,u) s h hr.1 (hu _ hr.2) hh (hw u hq)).1),
    centered_of_integrated hs hh iv ib h₀ hx hg⟩

/-- Lemma 3.1 for the interval-tested CDFs occurring in Lemma 3.2. -/
theorem one_sided_3_1 [IsFiniteMeasure ξ]
    (hi : IsOpen I) (hj : IsOpen J) (hs : Cumulative S)
    (hg : Measurable g) (ig : Integrable g)
    (hv : Measurable V) (iv : Integrable V)
    (hb : Measurable b) (ib : Integrable b)
    (hn : Measurable N) (in₀ : Integrable N) (nn : ∀ x, 0 ≤ N x)
    (hx : (volume : Measure Point).MutuallySingular ξ)
    (he : Tested S g V b (density volume N + ξ) I J) :
    ∀ᵐ p ∂(volume : Measure Point).restrict (I ×ˢ J), g p ≤ N p * V p :=
  integrated_product_bound hs hg ig hv iv hb ib hn in₀ nn hx
    ((ae_restrict_mem (hi.measurableSet.prod hj.measurableSet)).mono fun _ hp =>
      he.local_forms hs iv ib hi hj hp)

end LSV.ProductMeasure.Forward
