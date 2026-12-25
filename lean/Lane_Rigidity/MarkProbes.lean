/-
Section 8. One family of continuous tests controls escape to both
endpoints of the open mark space. The estimate is on the base
probability, before reweighting by the drift.
-/
module

public import Lane_Rigidity.MarkConvergence

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology unitInterval

namespace LSV.GridKernel
open Young BernsteinGrid RigidityGrid RateControl RateApprox GridStop ProductMeasure

def tailProbe (n : ℕ) (v : V) : ℝ := min (max v.val v.val⁻¹ / (n:ℝ)) 1

theorem tailProbe_cont (n : ℕ) : Continuous (tailProbe n) :=
  ((continuous_subtype_val.max (continuous_subtype_val.inv₀
    (fun v : V => ne_of_gt v.property))).div_const _).min continuous_const

theorem tailProbe_unit (n : ℕ) : UnitRow (tailProbe n) := by
  refine ⟨(tailProbe_cont n).measurable,fun v => ⟨le_min ?_ zero_le_one,min_le_right _ _⟩⟩
  have h : 0 < v.val := v.property
  exact div_nonneg (h.le.trans (le_max_left _ _)) (Nat.cast_nonneg _)

theorem tailProbe_window {n : ℕ} (hn : 0 < n) :
    ∃ C : Set V, IsCompact C ∧ ∀ v, v ∉ C → tailProbe n v = 1 := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let A := Icc (n:ℝ)⁻¹ (n:ℝ)
  have hA : A ⊆ range (Subtype.val : V → ℝ) := by
    intro x hx
    exact ⟨⟨x,lt_of_lt_of_le (inv_pos.mpr hn') hx.1⟩,rfl⟩
  refine ⟨Subtype.val ⁻¹' A,Subtype.isCompact_iff.mpr ?_,fun v hv => ?_⟩
  · rw [image_preimage_eq_of_subset hA]
    exact isCompact_Icc
  apply min_eq_right
  rw [le_div_iff₀ hn',one_mul]
  by_contra! h
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp h
  exact hv ⟨(inv_le_comm₀ hn' v.property).mpr h₂.le,h₁.le⟩

theorem tailProbe_tendsto (v : V) : Tendsto (fun n => tailProbe n v) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => max v.val v.val⁻¹ / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [tailProbe,min_eq_left zero_le_one] using
    h.min (tendsto_const_nhds (x := (1:ℝ)))

variable {Z : Type*} [MeasurableSpace Z] {Q : Measure Z} [IsFiniteMeasure Q]

theorem mark_probe (S : Steps Q) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ j in atTop,
      (∫ p, tailProbe n (positive (S.step j p.2 p.1)) ∂(timeVol 1).prod Q) ≤ ε := by
  let μ := (timeVol 1).prod Q
  let Y : ℝ × Z → V := fun p => positive (S.v p.2 p.1)
  have hm : Measurable Y := positive_meas.comp (S.measurable_v.comp measurable_swap)
  have hl : Tendsto (fun n => ∫ p, tailProbe n (Y p) ∂μ) atTop (𝓝 0) := by
    have hz : (0:ℝ) = ∫ _p, (0:ℝ) ∂μ := by simp
    conv_rhs => rw [hz]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((tailProbe_unit n).measurable.comp hm).aestronglyMeasurable)
      (integrable_const _)
    · exact fun n => Eventually.of_forall fun p => (tailProbe_unit n).norm_le (Y p)
    · exact Eventually.of_forall fun p => tailProbe_tendsto (Y p)
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hl.eventually (gt_mem_nhds (half_pos he)))).exists
  refine ⟨n,hn,?_⟩
  have hu := tailProbe_unit n
  have hd := mark_L1 S (tailProbe_cont n) hu tendsto_id
  filter_upwards [hd.eventually (gt_mem_nhds (half_pos he))] with j hj
  have h₁ : Integrable (fun p => tailProbe n (positive (S.step j p.2 p.1))) μ :=
    (hu.comp (positive_meas.comp ((S.measurable_step j).comp measurable_swap))).integrable
  have h₂ : Integrable (fun p => tailProbe n (Y p)) μ := (hu.comp hm).integrable
  have hle := (le_abs_self (∫ p, tailProbe n (positive (S.step j p.2 p.1)) -
    tailProbe n (Y p) ∂μ)).trans abs_integral_le_integral_abs
  rw [integral_sub h₁ h₂] at hle
  exact (sub_le_iff_le_add.mp (hle.trans (show _ ≤ ε/2 from le_of_lt hj))).trans
    ((add_le_add le_rfl (le_of_lt hn')).trans_eq (add_halves ε))

end LSV.GridKernel
