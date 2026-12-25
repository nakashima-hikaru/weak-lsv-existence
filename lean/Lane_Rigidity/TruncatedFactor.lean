/-
§8. Convergence of the clipped factor observations under the
unchanging base law. Only a.e. pathwise L¹ convergence is used;
the target itself need not be integrable on the product.
-/
module

public import Lane_Rigidity.DriftCutoff
public import Lane_Rigidity.ReferenceTransfer

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.RateApprox
open RateControl Young

variable {Z : Type*} [MeasurableSpace Z] {Q : Measure Z} [IsFiniteMeasure Q]
  {K : ℝ}

theorem min_lip (x y K : ℝ) : |min x K - min y K| ≤ |x-y| := by
  simpa only [sub_self,abs_zero,max_eq_left (abs_nonneg (x-y))] using
    abs_min_sub_min_le_max x K y K

theorem min_bound {x y K : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hK : 0 ≤ K) :
    |min x K - min y K| ≤ K :=
  abs_sub_le_window ⟨le_min hx hK,min_le_right _ _⟩ ⟨le_min hy hK,min_le_right _ _⟩

theorem trunc_step_L1 (S : Steps Q) (hK : 0 < K) :
    Tendsto (fun j => ∫ p, |min (S.step j p.1 p.2) K - min (S.v p.1 p.2) K| ∂Q.prod dt₁)
      atTop (𝓝 0) := by
  let f : ℕ → Z × ℝ → ℝ := fun j p =>
    |min (S.step j p.1 p.2) K - min (S.v p.1 p.2) K|
  have hm (j : ℕ) : Measurable (f j) :=
    absdiff_meas ((S.measurable_step j).min measurable_const)
      (S.measurable_v.min measurable_const)
  have hb (j : ℕ) : ∀ᵐ p ∂Q.prod dt₁, ‖f j p‖ ≤ K := by
    filter_upwards [S.positive_v] with p hp
    simp only [Real.norm_eq_abs,f,abs_abs]
    exact min_bound (S.positive_step _ _ _).le hp.le hK.le
  have hi (j : ℕ) : Integrable (f j) (Q.prod dt₁) :=
    (integrable_const K).mono' (hm j).aestronglyMeasurable (hb j)
  have hp := Measure.ae_ae_of_ae_prod S.positive_v
  have he : Tendsto (fun j => ∫ z, ∫ t, f j (z,t) ∂dt₁ ∂Q) atTop (𝓝 0) := by
    have hz : (0:ℝ) = ∫ _z:Z, (0:ℝ) ∂Q := by simp
    conv_rhs => rw [hz]
    apply tendsto_integral_of_dominated_convergence (fun _ => ∫ _t, K ∂dt₁)
      (fun j => (hi j).integral_prod_left.aestronglyMeasurable) (integrable_const _)
    · intro j
      filter_upwards [(hi j).prod_right_ae, Measure.ae_ae_of_ae_prod (hb j)] with z hz' hzb
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono_ae hz'.norm (integrable_const K) hzb)
    · filter_upwards [S.limit,S.target_int,hp] with z hl ht hv
      refine squeeze_zero' (Eventually.of_forall fun j => integral_nonneg fun _ => abs_nonneg _)
        ?_ hl
      refine Eventually.of_forall fun j => ?_
      have hf : Integrable (fun t => f j (z,t)) dt₁ := by
        refine (integrable_const K).mono'
          ((hm j).comp measurable_prodMk_left).aestronglyMeasurable ?_
        filter_upwards [hv] with t hp'
        simp only [Real.norm_eq_abs,f,abs_abs]
        exact min_bound (S.positive_step _ _ _).le hp'.le hK.le
      apply integral_mono hf ((S.section_int j z).sub ht).norm
      intro t
      change |min (S.step j z t) K - min (S.v z t) K| ≤ ‖S.step j z t - S.v z t‖
      rw [Real.norm_eq_abs]
      exact min_lip _ _ _
  exact he.congr fun j => (integral_prod _ (hi j)).symm

theorem trunc_factor_int (S : Steps Q) (hK : 0 < K) :
    Integrable (fun p => min (S.v p.1 p.2) K) (Q.prod dt₁) := by
  apply (integrable_const K).mono'
    (S.measurable_v.min (measurable_const (a := K))).aestronglyMeasurable
  filter_upwards [S.positive_v] with p hp
  simp only [Real.norm_eq_abs, Function.uncurry, abs_of_nonneg (le_min hp.le hK.le)]
  exact min_le_right _ _

end LSV.RateApprox
