module

public import Lane_Product.ScalarWindow
public import Lane_Product.CenteredLimit
public import Lane_Rigidity.ContinuousTests

@[expose] public section

/-!
# §8. From unit bounded continuous tests to the full weak-star topology.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BoundedContinuousFunction
namespace LSV.ProductMeasure
open BernsteinGrid

variable {α : Type*} [TopologicalSpace α] [NormalSpace α] [MeasurableSpace α]
  [BorelSpace α] {Λ : Measure α} [IsFiniteMeasure Λ] [Λ.WeaklyRegular]
  {rj : ℕ → α → ℝ} {r : α → ℝ}

omit [NormalSpace α] [IsFiniteMeasure Λ] [Λ.WeaklyRegular] in
theorem unnormalize
    (h : ∀ g : α →ᵇ ℝ, UnitTest (⇑g) →
      Tendsto (fun j => ∫ x, g x * rj j x ∂Λ) atTop (𝓝 (∫ x, g x * r x ∂Λ)))
    (g : α →ᵇ ℝ) :
    Tendsto (fun j => ∫ x, g x * rj j x ∂Λ) atTop (𝓝 (∫ x, g x * r x ∂Λ)) := by
  let k := ‖g‖ + 1
  have hk : 0 < k := by unfold k; positivity
  let f := k⁻¹ • g
  have hf : UnitTest (⇑f) := by
    refine ⟨f.continuous.measurable,fun x => ?_⟩
    change ‖k⁻¹ • g x‖ ≤ 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hk.le),inv_mul_le_iff₀ hk,mul_one]
    exact (g.norm_coe_le_norm x).trans (le_add_of_nonneg_right zero_le_one)
  have he (u : α → ℝ) : k * (∫ x, f x * u x ∂Λ) = ∫ x, g x * u x ∂Λ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change k * ((k⁻¹ * g x) * u x) = _
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ hk.ne',one_mul]
  simpa only [he] using (h f hf).const_mul k

omit [TopologicalSpace α] [NormalSpace α] [BorelSpace α] [IsFiniteMeasure Λ] [Λ.WeaklyRegular] in
theorem UnitRow.test_diff {g f : α → ℝ} (hr : UnitRow r)
    (hg : Integrable g Λ) (hf : Integrable f Λ) :
    |(∫ x, f x * r x ∂Λ) - ∫ x, g x * r x ∂Λ| ≤ ∫ x, ‖f x - g x‖ ∂Λ := by
  have h1 : UnitTest (fun _ : α => (1:ℝ)) := ⟨measurable_const,by simp⟩
  simpa only [one_mul,Real.norm_eq_abs] using Spread.unit_pair_difference h1 hr hf hg

omit [IsFiniteMeasure Λ] in
theorem RowWeakStar.of_bcf (hrj : ∀ j, UnitRow (rj j)) (hr : UnitRow r)
    (h : ∀ g : α →ᵇ ℝ, UnitTest (⇑g) →
      Tendsto (fun j => ∫ x, g x * rj j x ∂Λ) atTop (𝓝 (∫ x, g x * r x ∂Λ))) :
    RowWeakStar Λ rj r := by
  intro f hf
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨g,hg,hi⟩ := hf.exists_boundedContinuous_integral_sub_le hδ
  filter_upwards [Metric.tendsto_nhds.mp (unnormalize h g) _ hδ] with j hj
  rw [Real.dist_eq] at hj ⊢
  have ha := ((hrj j).test_diff hi hf).trans hg
  have hb := (hr.test_diff hi hf).trans hg
  rw [abs_sub_comm] at hb
  refine (abs_sub_le _ _ _).trans_lt (lt_of_le_of_lt
    (add_le_add ha (abs_sub_le _ (∫ x, g x * r x ∂Λ) _)) ?_)
  linarith only [hj,hb]

end LSV.ProductMeasure
