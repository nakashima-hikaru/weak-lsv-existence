/-
§8. Transfer a bounded, possibly moving test from H to H_j.
In particular the norm on the right is under the flux, not q.
-/
module

public import Lane_Rigidity.Reciprocal

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Young

variable {X : Type*} [MeasurableSpace X] {ν μ : Measure X}
  {H G f g : X → ℝ} {Hj : ℕ → X → ℝ} {C δ : ℝ}

theorem absdiff_meas (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => |f x - g x|) :=
  continuous_abs.measurable.comp (hf.sub hg)

theorem integral_weight_eq (hH : Integrable H ν) (hn : ∀ᵐ x ∂ν, 0 ≤ H x)
    (he : μ = ν.withDensity (fun x => ENNReal.ofReal (H x))) (F : X → ℝ) :
    (∫ x, F x ∂μ) = ∫ x, H x * F x ∂ν := by
  rw [he,integral_withDensity_eq_integral_toReal_smul₀
    hH.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hn] with x hx
  rw [ENNReal.toReal_ofReal hx,smul_eq_mul]

theorem weight_gap (hH : Integrable H ν) (hn : ∀ᵐ x ∂ν, 0 ≤ H x)
    (he : μ = ν.withDensity (fun x => ENNReal.ofReal (H x)))
    (hG : Integrable G ν) (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) :
    |(∫ x, G x * f x ∂ν) - ∫ x, f x ∂μ| ≤
      C * ∫ x, |G x - H x| ∂ν := by
  have hB : ∀ᵐ x ∂ν, ‖f x‖ ≤ C :=
    Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x
  have hi := hG.mul_bdd hf.aestronglyMeasurable hB
  have hj := hH.mul_bdd hf.aestronglyMeasurable hB
  rw [integral_weight_eq hH hn he, ← integral_sub hi hj, ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (hi.sub hj).abs ((hG.sub hH).abs.const_mul C)
  intro x
  change |G x * f x - H x * f x| ≤ C * |G x - H x|
  rw [← sub_mul,abs_mul,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)

theorem denom_transfer_bound (hδ : 0 < δ)
    (hH : Integrable H ν) (hn : ∀ᵐ x ∂ν, 0 ≤ H x)
    (he : μ = ν.withDensity (fun x => ENNReal.ofReal (H x)))
    (hG : Integrable G ν) (hf : Measurable f) (hg : Measurable g) :
    (∫ x, G x * |clippedInv δ (f x) - clippedInv δ (g x)| ∂ν) ≤
      (∫ x, |clippedInv δ (f x) - clippedInv δ (g x)| ∂μ)
        + (1 / δ) * ∫ x, |G x - H x| ∂ν := by
  have hc := (clippedInv_continuous hδ).measurable
  have hu := weight_gap hH hn he hG (absdiff_meas (hc.comp hf) (hc.comp hg))
    (C := 1 / δ) fun x => by rw [abs_abs]; exact clippedInv_abs_sub hδ _ _
  exact (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) hu))

/-- A general transfer lemma also applicable to the cell-by-cell
node comparison. Neither sign of the moving test is assumed. -/
theorem weight_limit (hH : Integrable H ν) (hn : ∀ᵐ x ∂ν, 0 ≤ H x)
    (he : μ = ν.withDensity (fun x => ENNReal.ofReal (H x)))
    (hi : ∀ j, Integrable (Hj j) ν)
    (ht : Tendsto (fun j => ∫ x, |Hj j x - H x| ∂ν) atTop (𝓝 0))
    {F : ℕ → X → ℝ} {z : ℝ} (hf : ∀ j, Measurable (F j))
    (hb : ∀ j x, |F j x| ≤ C)
    (hl : Tendsto (fun j => ∫ x, F j x ∂μ) atTop (𝓝 z)) :
    Tendsto (fun j => ∫ x, Hj j x * F j x ∂ν) atTop (𝓝 z) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hl ⊢
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    (show Tendsto (fun j => C * (∫ x, |Hj j x - H x| ∂ν) + ‖(∫ x, F j x ∂μ) - z‖)
      atTop (𝓝 0) by simpa using (ht.const_mul C).add hl)
  refine Eventually.of_forall fun j => ?_
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact (abs_sub_le _ (∫ x, F j x ∂μ) _).trans
    (add_le_add (weight_gap hH hn he (hi j) (hf j) (hb j)) le_rfl)


variable [IsFiniteMeasure μ] {m : ℕ → X → ℝ}

/-- The exact transfer estimate of §8 tends to zero. -/
theorem denom_transfer (hδ : 0 < δ)
    (hH : Integrable H ν) (hn : ∀ᵐ x ∂ν, 0 ≤ H x)
    (he : μ = ν.withDensity (fun x => ENNReal.ofReal (H x)))
    (hi : ∀ j, Integrable (Hj j) ν)
    (ht : Tendsto (fun j => ∫ x, |Hj j x - H x| ∂ν) atTop (𝓝 0))
    (hm : ∀ j, Measurable (m j)) (hg : Measurable g)
    (hl : TendstoInMeasure μ m atTop g) :
    Tendsto (fun j => ∫ x, Hj j x * |clippedInv δ (m j x) - clippedInv δ (g x)| ∂ν)
      atTop (𝓝 0) := by
  have hc := (clippedInv_continuous hδ).measurable
  refine weight_limit (C := 1 / δ) hH hn he hi ht ?_ ?_ (clippedInv_L1 hδ hm hg hl)
  · exact fun j => absdiff_meas (hc.comp (hm j)) (hc.comp hg)
  · intro j x
    rw [abs_abs]
    exact clippedInv_abs_sub hδ _ _

end LSV.Young
