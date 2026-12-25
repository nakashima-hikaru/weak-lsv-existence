/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
The auxiliary rigidity argument, compactification. An interval law with no endpoint mass is
identified by the continuous level relation before recovering v itself.
-/
module

public import Lane_Rigidity.TestExtension
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Rigidity
variable {α : Type*} [MeasurableSpace α]

/-- At the two endpoints this extension takes a dummy positive value.
Those two values never enter a recovery identity. -/
def undoLevel (u : ℝ) := if 0 < u ∧ u < 1 then u / (1-u) else 1

theorem undoLevel_pos (u : ℝ) : 0 < undoLevel u := by
  unfold undoLevel
  split
  · next h => exact div_pos h.1 (sub_pos.mpr h.2)
  · exact zero_lt_one

theorem undoLevel_measurable : Measurable undoLevel := by
  unfold undoLevel
  exact Measurable.ite (show MeasurableSet {a : ℝ | 0 < a ∧ a < 1} from measurableSet_Ioo)
    (measurable_id.div (measurable_const.sub measurable_id)) measurable_const

theorem undoLevel_level {x : ℝ} (hx : 0 < x) : undoLevel (level x) = x := by
  rw [undoLevel,ite_eq_left (level_mem hx),level_inverse hx]

theorem positive_integral (μ : Measure α) [IsProbabilityMeasure μ]
    {h : α → ℝ} (hi : Integrable h μ) (hp : ∀ᵐ x ∂μ, 0 < h x) :
    0 < ∫ x, h x ∂μ := by
  have hnn : 0 ≤ᵐ[μ] h := hp.mono (fun _ hx => hx.le)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) ?_
  intro hz
  have he := (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp hz.symm
  obtain ⟨x,hx,he'⟩ := (hp.and he).exists
  exact hx.ne' he'

/-- This step avoids any a priori moment assumption on P. The reciprocal
of 1−h may be unbounded; the equality follows at the level of measures. -/
theorem unweight_levels (P Q : Measure α) (h : α → ℝ) (hm : Measurable h)
    (hP : ∀ᵐ x ∂P, 0 < h x ∧ h x < 1) (hQ : ∀ᵐ x ∂Q, 0 < h x ∧ h x < 1)
    {m : ℝ} (hp : 0 < m)
    (he : P.withDensity (density h) =
      Q.withDensity (density (fun x => m*(1-h x)))) :
    P.withDensity (density (undoLevel ∘ h)) = ENNReal.ofReal m • Q := by
  let w := fun x => (1-h x)⁻¹
  have hw : Measurable (density w) := (measurable_const.sub hm).inv.ennreal_ofReal
  have hd : Measurable (density h) := hm.ennreal_ofReal
  have hg : Measurable (density (fun x => m*(1-h x))) :=
    (measurable_const.mul (measurable_const.sub hm)).ennreal_ofReal
  calc
    _ = (P.withDensity (density h)).withDensity (density w) := by
      rw [← withDensity_mul _ hd hw]
      apply withDensity_congr_ae
      filter_upwards [hP] with x hx
      change ENNReal.ofReal (undoLevel (h x)) =
        ENNReal.ofReal (h x) * ENNReal.ofReal ((1-h x)⁻¹)
      rw [undoLevel,ite_eq_left hx,div_eq_mul_inv,ENNReal.ofReal_mul hx.1.le]
    _ = _ := by
      rw [he,← withDensity_mul _ hg hw,← withDensity_const]
      apply withDensity_congr_ae
      filter_upwards [hQ] with x hx
      have h₀ := sub_pos.mpr hx.2
      change ENNReal.ofReal (m*(1-h x)) * ENNReal.ofReal ((1-h x)⁻¹) = ENNReal.ofReal m
      rw [← ENNReal.ofReal_mul (mul_nonneg hp.le h₀.le),mul_assoc,
        mul_inv_cancel₀ h₀.ne',mul_one]

variable [TopologicalSpace α] [HasOuterApproxClosed α] [BorelSpace α]

/-- Recover exact size bias and strict interiority of θ from the compact,
continuous identities tested on a row. -/
theorem recover_levels (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : α → ℝ) (hm : Measurable h) (hb : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hP : ∀ᵐ x ∂P, 0 < h x ∧ h x < 1) (hQ : ∀ᵐ x ∂Q, 0 < h x ∧ h x < 1)
    (θ : ℝ)
    (hrel : ∀ f : α → ℝ, Continuous f →
      (1-θ) * (∫ x, h x * f x ∂P) = θ * ∫ x, (1-h x)*f x ∂Q) :
    (0 < θ ∧ θ < 1) ∧
      P.withDensity (density (undoLevel ∘ h)) = ENNReal.ofReal (θ/(1-θ)) • Q := by
  have hi := bounded_integrable P hm (fun x => unit_abs (hb x))
  have hk (x : α) : 0 ≤ 1 - h x ∧ 1 - h x ≤ 1 :=
    ⟨sub_nonneg.mpr (hb x).2, sub_le_self _ (hb x).1⟩
  have hj : Integrable (fun x => 1-h x) Q :=
    bounded_integrable Q (measurable_const.sub hm) (fun x => unit_abs (hk x))
  have h₁ := positive_integral P hi (hP.mono (fun _ hx => hx.1))
  have h₂ := positive_integral Q hj (hQ.mono (fun _ hx => sub_pos.mpr hx.2))
  have h₃ := hrel (fun _ => 1) continuous_const
  simp only [mul_one] at h₃
  have ht := theta_interior h₁ h₂ h₃
  have hp := sub_pos.mpr ht.2
  let m := θ/(1-θ)
  have hm₀ : 0 < m := div_pos ht.1 hp
  refine ⟨ht,unweight_levels P Q h hm hP hQ hm₀ ?_⟩
  let g := fun x => m*(1-h x)
  have hg : Measurable g := measurable_const.mul (measurable_const.sub hm)
  have : IsFiniteMeasure (P.withDensity (density h)) := isFiniteMeasure_withDensity_ofReal hi.2
  have : IsFiniteMeasure (Q.withDensity (density g)) :=
    isFiniteMeasure_withDensity_ofReal (hj.const_mul m).2
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have eq (μ : Measure α) (w : α → ℝ) (hw : Measurable w) (hn : ∀ x, 0 ≤ w x) :
      (∫ x, f x ∂μ.withDensity (density w)) = ∫ x, w x * f x ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul (show Measurable (density w)
      from hw.ennreal_ofReal) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [smul_eq_mul,density,ENNReal.toReal_ofReal (hn x)]
  rw [eq P h hm (fun x => (hb x).1),
      eq Q g hg (fun x => mul_nonneg hm₀.le (hk x).1)]
  unfold g m
  simp_rw [mul_assoc (θ/(1-θ))]
  rw [integral_const_mul,div_mul_eq_mul_div,eq_div_iff hp.ne',mul_comm _ (1-θ)]
  exact hrel f f.continuous

end LSV.Rigidity
