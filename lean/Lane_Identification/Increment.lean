module

public import LSV.Statement
public import LSV.LagL2

@[expose] public section

/-!
# §8. Gaussian increments in the limiting filtration

The increment law below is derived directly from the full-past rectangle
identity of `Statement.IsBrownian`. No natural-filtration hypothesis or
martingale representation is used.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set LSV.Statement
open scoped ENNReal

namespace LSV.Identification

variable {S : Basis} {T s t : ℝ} {W : Proc S ℝ}

def inc (W : Proc S ℝ) (s t : ℝ) (ω : S.Ω) : ℝ := W t ω - W s ω

lemma inc_meas (hW : IsBrownian S T W)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Measurable[S.F t] (inc W s t) :=
  (hW.1.adapted t ⟨hs.trans hst, ht⟩).sub
    ((hW.1.adapted s ⟨hs, hst.trans ht⟩).mono (S.F.mono hst) le_rfl)

theorem increment_law (hW : IsBrownian S T W)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    {X : S.Ω → ℝ} (hx : Measurable[S.F s] X) :
    S.P.map (fun ω => (X ω, inc W s t ω)) =
      (S.P.map X).prod (gaussianReal 0 (Real.toNNReal (t-s))) := by
  have hx' := hx.mono (S.F.le s) le_rfl
  have hi := (inc_meas hW hs hst ht).mono (S.F.le t) le_rfl
  symm
  apply Measure.prod_eq
  intro E D hE hD
  rw [Measure.map_apply (hx'.prodMk hi) (hE.prod hD), Measure.map_apply hx' hE]
  change S.P ((X ⁻¹' E) ∩ {ω | W t ω - W s ω ∈ D}) = _
  simpa only [mul_one] using hW.2.2 s t hs hst ht (X ⁻¹' E) (hx hE) D hD

theorem increment_mul (hW : IsBrownian S T W)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    {X : S.Ω → ℝ} (hx : Measurable[S.F s] X) (hxi : Integrable X S.P)
    {g : ℝ → ℝ} (hg : Measurable g)
    (hgi : Integrable g (gaussianReal 0 (Real.toNNReal (t-s)))) :
    Integrable (fun ω => X ω * g (inc W s t ω)) S.P ∧
    (∫ ω, X ω * g (inc W s t ω) ∂S.P) =
      (∫ ω, X ω ∂S.P) * ∫ x, g x ∂gaussianReal 0 (Real.toNNReal (t-s)) := by
  have hx' := hx.mono (S.F.le s) le_rfl
  have hi := (inc_meas hW hs hst ht).mono (S.F.le t) le_rfl
  have hpair := hx'.prodMk hi
  have hmap := increment_law hW hs hst ht hx
  have hid : Integrable id (S.P.map X) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hx'.aemeasurable).mpr hxi
  have hf : Measurable (fun p : ℝ × ℝ => p.1 * g p.2) :=
    measurable_fst.mul (hg.comp measurable_snd)
  constructor
  · have hp := hid.mul_prod hgi
    rw [← hmap] at hp
    exact hp.comp_measurable hpair
  · erw [← integral_map hpair.aemeasurable hf.aestronglyMeasurable, hmap,
      integral_prod_mul (fun x : ℝ => x) g, integral_map hx'.aemeasurable measurable_id'.aestronglyMeasurable]

lemma centered_second (s t : ℝ) (h : s ≤ t) :
    (∫ x, x^2 ∂gaussianReal 0 (Real.toNNReal (t-s))) = t-s := by
  have hh := variance_fun_id_gaussianReal (μ := 0) (v := Real.toNNReal (t-s))
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hh
  simpa [Real.coe_toNNReal _ (sub_nonneg.mpr h)] using hh

theorem increment_square (hW : IsBrownian S T W)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    {X : S.Ω → ℝ} (hx : Measurable[S.F s] X) (hxi : MemLp X 2 S.P) :
    MemLp (fun ω => X ω * inc W s t ω) 2 S.P ∧
    (∫ ω, (X ω * inc W s t ω)^2 ∂S.P) =
      (∫ ω, (X ω)^2 ∂S.P) * (t-s) := by
  obtain ⟨hi, he⟩ := increment_mul hW hs hst ht (hx.pow_const 2) hxi.integrable_sq
    (g := fun x => x^2) (measurable_id'.pow_const 2)
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  have hm : Measurable (fun ω => X ω * inc W s t ω) := (hx.mono (S.F.le s) le_rfl).mul
    ((inc_meas hW hs hst ht).mono (S.F.le t) le_rfl)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  rw [centered_second s t hst] at he
  simpa only [mul_pow] using And.intro hi he

theorem increment_orthogonal (hW : IsBrownian S T W)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    {X Y : S.Ω → ℝ} (hx : Measurable[S.F s] X) (hxi : MemLp X 2 S.P)
    (hy : Measurable[S.F s] Y) (hyi : MemLp Y 2 S.P) :
    (∫ ω, Y ω * (X ω * inc W s t ω) ∂S.P) = 0 := by
  have h := (increment_mul hW hs hst ht (hy.mul hx) (hyi.integrable_mul hxi)
    measurable_id ((memLp_id_gaussianReal' 2 (by norm_num)).integrable (by norm_num))).2
  simp only [Pi.mul_apply, id_eq, integral_id_gaussianReal, mul_zero] at h
  simpa only [id_eq, mul_assoc] using h

end LSV.Identification
