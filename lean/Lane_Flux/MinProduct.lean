module

public import Lane_Flux.TrueCells

@[expose] public section

/-!
# §5, gridconv. Truncated products without a product upper bound

Only the limiting product must be integrable. The first sequence need
only dominate its L¹-convergent minorant, allowing arbitrary singular
reference mass. The other factor is nonnegative.
-/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LSV.BernsteinGrid

def largePair (r x y : ℝ) : ℝ := if x ≤ r ∧ y ≤ r then 0 else x*y

lemma largePair_bounds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (r : ℝ) :
    largePair r x y ∈ Icc 0 (x*y) := by
  unfold largePair
  split <;> simp [mul_nonneg hx hy]

lemma largePair_est {r x y u a b : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hb : 0 ≤ b) (ha : u ≤ a) :
    |min (a*b) (x*y) - x*y| ≤ largePair r x y + r * (|u-x| + |b-y|) := by
  rw [abs_of_nonpos (sub_nonpos.mpr (min_le_right _ _)),neg_sub]
  have hp := mul_nonneg hr (add_nonneg (abs_nonneg (u-x)) (abs_nonneg (b-y)))
  unfold largePair
  split
  · rename_i h
    have hux : x - min x u ≤ |u-x| := by
      rcases le_total x u with H|H
      · rw [min_eq_left H,sub_self]
        exact abs_nonneg _
      · rw [min_eq_right H,abs_sub_comm]
        exact le_abs_self _
    have hby : y-b ≤ |b-y| := by rw [abs_sub_comm]; exact le_abs_self _
    have h1 := mul_le_mul hux h.2 hy (abs_nonneg _)
    have h2 := mul_le_mul hby ((min_le_left x u).trans h.1) (le_min hx hu) (abs_nonneg _)
    have h3 := mul_le_mul_of_nonneg_right ((min_le_right x u).trans ha) hb
    rcases le_total (a*b) (x*y) with h'|h'
    · rw [min_eq_left h']
      linarith only [h1,h2,h3]
    · rw [min_eq_right h',sub_self,zero_add]
      exact hp
  · have h := le_min (mul_nonneg (hu.trans ha) hb) (mul_nonneg hx hy)
    linarith only [hp,h]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {x y : X → ℝ}

lemma largePair_int (hxm : Measurable x) (hym : Measurable y)
    (hxi : ∀ z, 0 ≤ x z) (hyi : ∀ z, 0 ≤ y z)
    (hi : Integrable (fun z ↦ x z * y z) μ) (r : ℝ) :
    Integrable (fun z ↦ largePair r (x z) (y z)) μ := by
  apply hi.mono'
  · exact (Measurable.ite ((measurableSet_le hxm measurable_const).inter
      (measurableSet_le hym measurable_const)) measurable_const
      (hxm.mul hym)).aestronglyMeasurable
  · filter_upwards with z
    have h := largePair_bounds (hxi z) (hyi z) r
    rw [Real.norm_of_nonneg h.1]
    exact h.2

lemma largePair_limit (hxm : Measurable x) (hym : Measurable y)
    (hxi : ∀ z, 0 ≤ x z) (hyi : ∀ z, 0 ≤ y z)
    (hi : Integrable (fun z ↦ x z * y z) μ) :
    Tendsto (fun n : ℕ ↦ ∫ z, largePair n (x z) (y z) ∂μ) atTop (𝓝 0) := by
  rw [← integral_zero (μ := μ) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence _
    (fun n ↦ (largePair_int hxm hym hxi hyi hi n).1) hi ?_ ?_
  · intro n
    filter_upwards with z
    have h := largePair_bounds (hxi z) (hyi z) n
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  · filter_upwards with z
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (x z)),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (y z))] with n hn hn'
    simp [largePair,hn,hn']

theorem min_product_L1 (hxm : Measurable x) (hym : Measurable y)
    (hxi : ∀ z, 0 ≤ x z) (hyi : ∀ z, 0 ≤ y z)
    (hi : Integrable (fun z ↦ x z * y z) μ) {u a b : ℕ → X → ℝ}
    (hgood : ∀ᶠ n in atTop, Measurable (a n) ∧ Measurable (b n) ∧
      (∀ᵐ z ∂μ, 0 ≤ u n z ∧ u n z ≤ a n z ∧ 0 ≤ b n z) ∧
      Integrable (fun z ↦ |u n z - x z|) μ ∧ Integrable (fun z ↦ |b n z - y z|) μ)
    (hu : Tendsto (fun n ↦ ∫ z, |u n z - x z| ∂μ) atTop (𝓝 0))
    (hb : Tendsto (fun n ↦ ∫ z, |b n z - y z| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z, |min (a n z*b n z) (x z*y z) - x z*y z| ∂μ)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r,hr⟩ := ((largePair_limit hxm hym hxi hyi hi).eventually_lt_const hε).exists
  have ht := ((hu.add hb).const_mul (r:ℝ)).const_add
    (∫ z, largePair r (x z) (y z) ∂μ)
  rw [zero_add,mul_zero,add_zero] at ht
  filter_upwards [hgood,ht.eventually_lt_const hr] with n hn h
  obtain ⟨ham,hbm,hpos,hui,hbi⟩ := hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  refine lt_of_le_of_lt ?_ h
  dsimp only
  have htI := largePair_int hxm hym hxi hyi hi r
  have hsI : Integrable (fun z ↦ |u n z - x z| + |b n z - y z|) μ := hui.add hbi
  rw [← integral_add hui hbi, ← integral_const_mul, ← integral_add htI (hsI.const_mul _)]
  have hle : ∀ᵐ z ∂μ, |min (a n z*b n z) (x z*y z) - x z*y z| ≤
      largePair r (x z) (y z) + r * (|u n z - x z| + |b n z - y z|) := by
    filter_upwards [hpos] with z hz
    exact largePair_est (Nat.cast_nonneg _) (hxi z) (hyi z) hz.1 hz.2.2 hz.2.1
  have hm : Measurable (fun z ↦ |min (a n z*b n z) (x z*y z) - x z*y z|) :=
    continuous_abs.measurable.comp (((ham.mul hbm).min (hxm.mul hym)).sub (hxm.mul hym))
  have hR := htI.add (hsI.const_mul (r:ℝ))
  refine integral_mono_ae (hR.mono' hm.aestronglyMeasurable ?_) hR hle
  filter_upwards [hle] with z hz
  simpa only [Real.norm_eq_abs,abs_abs,Pi.add_apply] using hz

end LSV.BernsteinGrid
