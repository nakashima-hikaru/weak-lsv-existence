module

public import Lane_Product.PathDerivative
public import Lane_Product.WeakTransport
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# §8. Passing the spatial difference quotients and CDF multipliers.

The difference quotient is evaluated on the entire real line. In particular
we only restrict to the original spatial rectangle *after* taking limits.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace LSV.ProductMeasure
open Forward

variable {u a t s : ℝ} {k j : ℝ → ℝ} {d : ℕ → ℝ}
  {G S : Point → ℝ} {Gj Sj : ℕ → Point → ℝ}

def dProbe (k : ℝ → ℝ) (d y : ℝ) : ℝ := (k (y+d)-k y)/d

theorem supported_bound (h : Continuous k) (hs : ∀ y, a ≤ |y-u| → k y = 0) :
    HasCompactSupport k ∧ ∃ L : ℝ, 0 ≤ L ∧ ∀ y, ‖k y‖ ≤ L := by
  have hset : Function.support k ⊆ Icc (u-a) (u+a) := by
    intro y hy
    have hh := abs_lt.mp (lt_of_not_ge fun h => hy (hs y h))
    exact ⟨by linarith, by linarith⟩
  refine ⟨HasCompactSupport.of_support_subset_isCompact isCompact_Icc hset, ?_⟩
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := u-a) (b := u+a)).exists_bound_of_continuousOn
    h.continuousOn
  refine ⟨max 0 L, le_max_left _ _, fun y => ?_⟩
  by_cases hy : k y = 0
  · simp [hy]
  exact (hL _ (hset hy)).trans (le_max_right _ _)

theorem probe_integrable (q : Probe u a k j) : Integrable k :=
  q.continuous.integrable_of_hasCompactSupport
    (supported_bound q.continuous fun _ h => (q.support _ h).1).1

theorem probe_constant (q : Probe u a k j) :
    ∃ L, MovingTest volume (fun _ => k) k L := by
  obtain ⟨L,hL,hk⟩ := (supported_bound q.continuous fun _ h => (q.support _ h).1).2
  exact ⟨L,hL,q.continuous.measurable,fun _ => q.continuous.measurable,
    hk,fun _ => hk,Eventually.of_forall fun _ => tendsto_const_nhds⟩

theorem probe_increment (q : Probe u a k j) (hd : ∀ i, 0 < d i)
    (hd₀ : Tendsto d atTop (𝓝 0)) :
    ∃ L, MovingTest volume (fun i => dProbe k (d i)) j L := by
  obtain ⟨L,hL,hj⟩ := (supported_bound q.cont fun _ h => (q.support _ h).2).2
  have hd' : Tendsto d atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hd₀,Eventually.of_forall hd⟩
  refine ⟨L,hL,q.cont.measurable,?_,hj,?_,?_⟩
  · intro i
    exact (((q.continuous.comp (continuous_id.add continuous_const)).sub
      q.continuous).div_const _).measurable
  · intro i y
    obtain ⟨c,_,hc⟩ := exists_hasDerivAt_eq_slope k j (lt_add_of_pos_right y (hd i))
      q.continuous.continuousOn (fun x _ => q.derivative x)
    rw [add_sub_cancel_left] at hc
    exact (congrArg (fun w => ‖w‖) hc.symm).le.trans (hj c)
  · apply Eventually.of_forall
    intro y
    simpa only [Function.comp_def, smul_eq_mul,dProbe,div_eq_inv_mul] using
      (q.derivative y).tendsto_slope_zero_right.comp hd'

/-- CDF convergence is available at every time of a coarse interval,
but the spatial exceptional set depends on the time. -/
structure SliceLimit (Sj : ℕ → Point → ℝ) (S : Point → ℝ) (t s : ℝ) : Prop where
  row : UnitRow S
  each : ∀ i, UnitRow (Sj i)
  converge : ∀ r ∈ Icc t s, ∀ᵐ y : ℝ, Tendsto (fun i => Sj i (r,y)) atTop (𝓝 (S (r,y)))

theorem SliceLimit.subseq (hs : SliceLimit Sj S t s) {l : ℕ → ℕ} (hl : StrictMono l) :
    SliceLimit (fun i => Sj (l i)) S t s :=
  ⟨hs.row,fun i => hs.each (l i),
    fun r hr => (hs.converge r hr).mono fun _ h => h.comp hl.tendsto_atTop⟩

theorem const_one_slice (t s : ℝ) :
    SliceLimit (fun _ _ => 1) (fun _ => 1) t s :=
  have h : UnitRow (fun _ : Point => 1) := ⟨measurable_const,fun _ => by simp⟩
  ⟨h,fun _ => h,fun _ _ => Eventually.of_forall fun _ => tendsto_const_nhds⟩

theorem SliceLimit.square (hs : SliceLimit Sj S t s) :
    SliceLimit (fun i v => Sj i v ^ 2) (fun v => S v ^ 2) t s := by
  have sq {f : Point → ℝ} (h : UnitRow f) : UnitRow (fun v => f v ^ 2) := by
    simpa only [sq] using h.mul h
  exact ⟨sq hs.row, fun i => sq (hs.each i),
    fun r hr => (hs.converge r hr).mono fun _ h => h.pow 2⟩

theorem SliceLimit.mass_limit (hs : SliceLimit Sj S t s) (q : Probe u a k j)
    {r : ℝ} (hr : r ∈ Icc t s) :
    Tendsto (fun i => mass (Sj i) k r) atTop (𝓝 (mass S k r)) := by
  apply tendsto_integral_of_dominated_convergence (fun y => ‖k y‖)
  · intro i
    exact (q.continuous.measurable.mul
      ((hs.each i).measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  · exact (probe_integrable q).norm
  · intro i
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left ((hs.each i).norm_le _) (norm_nonneg _)).trans_eq (mul_one _)
  · exact (hs.converge r hr).mono fun y h => h.const_mul (k y)

def multiplier (t s : ℝ) (G : Point → ℝ) (k : ℝ → ℝ) (x : Point) :=
  if x.1 ∈ Ioc t s then G x * k x.2 else 0

theorem multiplier_meas (hG : UnitRow G) (hk : Measurable k) :
    Measurable (multiplier t s G k) :=
  Measurable.ite (measurable_fst measurableSet_Ioc)
    (hG.measurable.mul (hk.comp measurable_snd)) measurable_const

theorem multiplier_bound (hG : UnitRow G) {L : ℝ} (hL : 0 ≤ L) (hk : ∀ y, ‖k y‖ ≤ L) :
    ∀ x, ‖multiplier t s G k x‖ ≤ L := by
  intro x
  unfold multiplier
  split
  · rw [norm_mul]
    exact (mul_le_mul (hG.norm_le _) (hk _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rwa [norm_zero]

theorem SliceLimit.moving (hG : SliceLimit Gj G t s) {L : ℝ} {kj : ℕ → ℝ → ℝ}
    (hk : MovingTest volume kj k L) :
    MovingTest volume (fun i => multiplier t s (Gj i) (kj i)) (multiplier t s G k) L := by
  refine ⟨hk.nonneg,multiplier_meas hG.row hk.measurable,
    fun i => multiplier_meas (hG.each i) (hk.each i),
    multiplier_bound hG.row hk.nonneg hk.bound,
    fun i => multiplier_bound (hG.each i) hk.nonneg (hk.bound_j i),?_⟩
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_tendsto_fun (fun i => multiplier_meas (hG.each i) (hk.each i))
      (multiplier_meas hG.row hk.measurable))).mpr
  apply Eventually.of_forall
  intro r
  by_cases hr : r ∈ Ioc t s
  · filter_upwards [hG.converge r (Ioc_subset_Icc_self hr),hk.ae_limit] with y h₁ h₂
    simpa [multiplier,hr] using h₁.mul h₂
  · exact Eventually.of_forall fun y => by simp [multiplier,hr]

end LSV.ProductMeasure
