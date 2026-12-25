module

public import LSV.GridPairLaw

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped NNReal unitInterval
namespace LSV.BernsteinGrid.Block
open Arrows
variable {ι : Type*} [Fintype ι] {N : ℕ} (B : Block ι N)
open Identification ProbabilityTheory TauCeti TauCeti.Probability

def crossTest (i : ι) (k₀ : Node N) (z : ℝ × Segment N) :=
  B.Mrow i k₀ B.b z.2.1 * z.1

def rootTest (i : ι) (k₀ : Node N) (κ : ℝ) (z : ℝ × Segment N) :=
  B.rootSum i k₀ κ B.b z.2.1

theorem Mrow_meas (i : ι) (k₀ : Node N) (t : ℝ) :
    Measurable (B.Mrow i k₀ t) :=
  ((B.Mrow_mart i k₀).1 t).measurable.mono ((history Prod.fst).le t) le_rfl

theorem crossTest_meas (i : ι) (k₀ : Node N) : Measurable (B.crossTest i k₀) :=
  ((B.Mrow_meas i k₀ B.b).comp measurable_snd.fst).mul measurable_fst

theorem rootTest_meas (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) :
    Measurable (B.rootTest i k₀ κ) := by
  have hs := (B.historyI.le 1)
  have hh := ((B.Hrow_mart i k₀ hκ).1 1).measurable.mono hs le_rfl
  have hc := ((B.MH_cross i k₀ hκ).1 1).measurable.mono hs le_rfl
  have he := ((B.Mrow_meas i k₀ (B.time 1)).mul hh).sub hc
  have hr : Measurable (B.rootSum i k₀ κ B.b) := by
    simpa only [B.time_end,Pi.mul_def,Pi.sub_def,sub_sub_cancel] using he
  exact hr.comp measurable_snd.fst

theorem crossTest_int (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) :
    Integrable (B.crossTest i k₀) (B.rows hκ (k₀,i) : Measure (ℝ × Segment N)) := by
  refine ((B.pair_law i k₀ hκ).integrable_comp (B.crossTest_meas i k₀).aestronglyMeasurable).mp ?_
  have hk : Integrable (fun x ↦ B.Khat i k₀ hκ 1 x ^ 2) (B.auxLaw i) :=
    (((B.Khat_bracket i k₀ hκ).integrable 1).add
      (integrable_const ((B.b - B.s) * ((1:I):ℝ)))).congr (ae_of_all _ fun _ ↦ sub_add_cancel _ _)
  exact Fill.mixed_int ((B.Mrow_meas i k₀ B.b).comp measurable_fst)
    (((B.Khat_mart i k₀ hκ).1 1).measurable.mono ((B.auxF i k₀ hκ).le 1) le_rfl)
    ((B.Mrow_sq_int i k₀ _).comp_fst _) hk

/-- The cross bracket is used as a row expectation, with the terminal
increment in *unscaled* units. Both sides are integrable under that
row's own law; no bound uniform in the row is assumed. -/
theorem rows_cross (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) :
    let R := (B.rows hκ (k₀,i) : Measure (ℝ × Segment N))
    Integrable (B.rootTest i k₀ κ) R ∧
      (∫ z, B.crossTest i k₀ z ∂R) = ∫ z, B.rootTest i k₀ κ z ∂R := by
  let R := (B.rows hκ (k₀,i) : Measure (ℝ × Segment N))
  let f := B.crossTest i k₀ - B.rootTest i k₀ κ
  have hm : Measurable f := (B.crossTest_meas i k₀).sub (B.rootTest_meas _ _ hκ)
  have hi : Integrable f R := by
    refine ((B.pair_law i k₀ hκ).integrable_comp hm.aestronglyMeasurable).mp ?_
    have h := (B.Khat_cross i k₀ hκ).integrable 1
    rw [B.time_end] at h
    exact h
  have hz : (∫ z, f z ∂R) = 0 := by
    have he := (B.Khat_cross i k₀ hκ).setIntegral_eq
      (show (0:I) ≤ 1 from zero_le_one) (@MeasurableSet.univ _ (B.auxF i k₀ hκ 0))
    simp only [setIntegral_univ,B.time_start,B.time_end] at he
    rw [show R = (B.auxLaw i).map (B.pair i k₀ hκ) from rfl,
      integral_map (B.pair_meas i k₀ hκ).aemeasurable hm.aestronglyMeasurable]
    refine he.symm.trans (integral_eq_zero_of_ae ?_)
    filter_upwards [B.Khat_start i k₀ hκ] with x hx
    simp [hx,rootSum]
  have hh := B.crossTest_int i k₀ hκ
  have hr : Integrable (B.rootTest i k₀ κ) R :=
    (hh.sub hi).congr (ae_of_all _ fun _ ↦ sub_sub_cancel _ _)
  refine ⟨hr,sub_eq_zero.mp ?_⟩
  rw [← integral_sub hh hr]
  exact hz

end LSV.BernsteinGrid.Block
