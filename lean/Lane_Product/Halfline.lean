module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Moving half-lines under weak convergence of finite measures.

The two cumulative grid functions use thresholds displaced from the
test price by plus or minus half a mesh. Neither the limiting law nor
the grid laws need be nonatomic.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace LSV.ProductMeasure

variable {μ : FiniteMeasure ℝ} {μj : ℕ → FiniteMeasure ℝ}
  {x : ℝ} {xj : ℕ → ℝ}

theorem ae_nonatom (m : Measure ℝ) [IsFiniteMeasure m] :
    ∀ᵐ y : ℝ, m {y} = 0 := by
  have hc : Set.Countable {i : ℝ | 0 < m {i}} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (As := fun x : ℝ => {x})
      (fun _ => measurableSet_singleton _) (fun _ _ h => disjoint_singleton.mpr h)
  rw [ae_iff]
  exact measure_mono_null (fun _ h => pos_iff_ne_zero.mpr h) (hc.measure_zero volume)

theorem moving_closed_upper (hm : Tendsto μj atTop (𝓝 μ))
    {B C : ℕ → Set ℝ} (hc : ∀ n, IsClosed (C n)) (ha : Antitone C)
    (hb : ∀ n, ∀ᶠ i in atTop, B i ⊆ C n) {b : ℝ≥0∞}
    (hu : (μ : Measure ℝ) (⋂ n, C n) < b) :
    ∀ᶠ i in atTop, (μj i : Measure ℝ) (B i) < b := by
  have ht := tendsto_measure_iInter_atTop (μ := (μ : Measure ℝ))
    (fun n => (hc n).measurableSet.nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hu)).exists
  have hs := (FiniteMeasure.limsup_measure_closed_le_of_tendsto hm (hc n)).trans_lt hn
  filter_upwards [hb n,eventually_lt_of_limsup_lt hs] with i hi hi'
  exact (measure_mono hi).trans_lt hi'

theorem moving_halfline (hm : Tendsto μj atTop (𝓝 μ))
    (hx : (μ : Measure ℝ) {x} = 0) (h : Tendsto xj atTop (𝓝 x)) :
    Tendsto (fun i => (μj i : Measure ℝ) (Iic (xj i))) atTop
      (𝓝 ((μ : Measure ℝ) (Iic x))) := by
  let ε (n : ℕ) := 1 / ((n:ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ha : Antitone ε := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity : (0:ℝ) < (i:ℝ)+1)
      (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hl : (⋂ n, Iic (x+ε n)) = Iic x := by
    ext y
    simp only [mem_iInter,mem_Iic]
    constructor
    · intro hy
      have h₀ := ge_of_tendsto (ht.const_add x) (Eventually.of_forall hy)
      rwa [add_zero] at h₀
    · intro hy n
      exact hy.trans (le_add_of_nonneg_right (hε n).le)
  have hr : (⋂ n, Ici (x-ε n)) = Ici x := by
    ext y
    simp only [mem_iInter,mem_Ici]
    constructor
    · intro hy
      have h₀ := le_of_tendsto (ht.const_sub x) (Eventually.of_forall hy)
      rwa [sub_zero] at h₀
    · intro hy n
      exact (sub_le_self x (hε n).le).trans hy
  apply tendsto_order.mpr
  constructor
  · intro a hlow
    have hu : Tendsto (fun n => (μj n : Measure ℝ) univ) atTop
        (𝓝 ((μ : Measure ℝ) univ)) := by
      simpa only [FiniteMeasure.ennreal_mass] using ENNReal.tendsto_coe.mpr hm.mass
    have he := measure_union_add_inter (μ := (μ : Measure ℝ)) (Iic x) (measurableSet_Ici (a := x))
    rw [Iic_union_Ici,Iic_inter_Ici,Icc_self,hx,add_zero] at he
    have h₁ := ENNReal.add_lt_add_right (measure_ne_top (μ : Measure ℝ) (Ici x)) hlow
    rw [← he] at h₁
    obtain ⟨b,hb,hb'⟩ := exists_between h₁
    let δ := b - (a + (μ : Measure ℝ) (Ici x))
    have hd : 0 < δ := tsub_pos_of_lt hb
    have hud : (μ : Measure ℝ) (⋂ n, Ici (x-ε n)) < (μ : Measure ℝ) (Ici x) + δ := by
      rw [hr]
      exact ENNReal.lt_add_right (measure_ne_top _ _) hd.ne'
    have hmu := moving_closed_upper (B := fun i => Ici (xj i)) hm (fun n => isClosed_Ici)
      (fun _ _ hij => Ici_subset_Ici.mpr (sub_le_sub_left (ha hij) x))
      (fun n => (h.eventually (lt_mem_nhds (sub_lt_self x (hε n)))).mono
        fun _ h' => Ici_subset_Ici.mpr h'.le) hud
    filter_upwards [hmu,hu.eventually (lt_mem_nhds hb')] with i hi hi'
    by_contra! hi₀
    apply not_le.mpr hi'
    calc
      (μj i : Measure ℝ) univ = (μj i : Measure ℝ) (Iic (xj i) ∪ Ici (xj i)) :=
        by rw [Iic_union_Ici]
      _ ≤ (μj i : Measure ℝ) (Iic (xj i)) + (μj i : Measure ℝ) (Ici (xj i)) :=
        measure_union_le _ _
      _ ≤ a + ((μ : Measure ℝ) (Ici x) + δ) := add_le_add hi₀ hi.le
      _ = b := by rw [← add_assoc, add_tsub_cancel_of_le hb.le]
  · intro b hb
    rw [← hl] at hb
    exact moving_closed_upper hm (fun n => isClosed_Iic)
      (fun _ _ hij => Iic_subset_Iic.mpr (add_le_add_right (ha hij) x))
      (fun n => (h.eventually (gt_mem_nhds (lt_add_of_pos_right x (hε n)))).mono
        fun _ h' => Iic_subset_Iic.mpr h'.le) hb

theorem moving_cdf_ae (hm : Tendsto μj atTop (𝓝 μ)) {cut : ℕ → ℝ → ℝ}
    (hc : ∀ y, Tendsto (fun i => cut i y) atTop (𝓝 y)) :
    ∀ᵐ y : ℝ, Tendsto (fun i => (μj i : Measure ℝ).real (Iic (cut i y))) atTop
      (𝓝 ((μ : Measure ℝ).real (Iic y))) := by
  filter_upwards [ae_nonatom (μ : Measure ℝ)] with y hy
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (moving_halfline hm hy (hc y))

end LSV.ProductMeasure
