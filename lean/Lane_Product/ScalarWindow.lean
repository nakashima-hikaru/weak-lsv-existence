module

public import Lane_Product.GridAverager

@[expose] public section

/-!
# §8. The cost of the two approximations in the first row:
bounded continuous rate replacement and cell oscillation.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BoundedContinuousFunction
namespace LSV.ProductMeasure.Spread
open BernsteinGrid

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v z A k : α → ℝ}

theorem unit_pair_difference (hu : UnitTest u) (hz : UnitRow z)
    (hA : Integrable A μ) (hk : Integrable k μ) :
    |(∫ x, u x * (A x * z x) ∂μ) - ∫ x, u x * (k x * z x) ∂μ| ≤
      ∫ x, |A x - k x| ∂μ := by
  rw [← integral_sub (hu.mul_left (hz.mul_right hA)) (hu.mul_left (hz.mul_right hk)),
      ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hA.sub hk).abs
  apply Eventually.of_forall
  intro x
  simp only [Pi.sub_apply,← mul_sub,← sub_mul,Real.norm_eq_abs,abs_mul]
  have h₁ : |u x| ≤ 1 := (Real.norm_eq_abs _).symm.le.trans (hu.bound x)
  have h₂ : |z x| ≤ 1 := (Real.norm_eq_abs _).symm.le.trans (hz.norm_le x)
  exact (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans
    (by simpa only [one_mul,mul_one] using mul_le_mul_of_nonneg_left h₂ (abs_nonneg (A x-k x)))

theorem unit_pair_spread [IsProbabilityMeasure μ] (hu : UnitTest u) (hv : UnitTest v)
    (hz : UnitRow z) (hA : Integrable A μ) (hk : Integrable k μ)
    {δ M : ℝ} (hδ : 0 ≤ δ) (hb : ∀ x, |k x| ≤ M)
    (he : ∀ᵐ x ∂μ, |u x - v x| ≤ δ) :
    |(∫ x, u x * (A x * z x) ∂μ) - ∫ x, v x * (k x * z x) ∂μ| ≤
      (∫ x, |A x - k x| ∂μ) + δ * M := by
  refine (abs_sub_le _ (∫ x, u x * (k x * z x) ∂μ) _).trans
    (add_le_add (unit_pair_difference hu hz hA hk) ?_)
  rw [← integral_sub (hu.mul_left (hz.mul_right hk)) (hv.mul_left (hz.mul_right hk)),
      ← Real.norm_eq_abs]
  have hi : (∫ _ : α, δ * M ∂μ) = δ * M := by simp
  refine le_trans (norm_integral_le_of_norm_le (integrable_const (δ * M)) ?_) hi.le
  filter_upwards [he] with x hx
  rw [Real.norm_eq_abs,← sub_mul,abs_mul,abs_mul]
  have h₁ : |z x| ≤ 1 := (Real.norm_eq_abs _).symm.le.trans (hz.norm_le x)
  exact mul_le_mul hx ((mul_le_mul_of_nonneg_left h₁ (abs_nonneg (k x))).trans
    (by simpa only [mul_one] using hb x)) (by positivity) hδ

variable {n : ℕ → ℕ}

/-- Only the cell width, not integrability of the unregularized ratio,
enters the modulus of continuity. -/
theorem avg_close (hn : ∀ i, 0 < n i) (hL : Tendsto n atTop atTop)
    (g : ST →ᵇ ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc (0:ℝ) 1, ∀ k : Node (n j),
      |avg g t k - g (t,site (n j) k.val)| ≤ δ := by
  have hU := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 2)).uniformContinuousOn_of_continuous
      g.continuous.continuousOn
  obtain ⟨η,hη,hc⟩ := Metric.uniformContinuousOn_iff.mp hU _ hδ
  have hm : Tendsto (fun j => (n j:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hL)
  filter_upwards [hm.eventually (gt_mem_nhds hη)] with j hj
  intro t ht k
  let x := site (n j) k.val
  have hn' : 0 < (n j:ℝ) := by exact_mod_cast hn j
  have hk := Nat.le_of_lt_succ k.isLt
  have hl := cell_length (hn j) hk
  have h1 (y) (hy : y ∈ cell (n j) k.val) : ‖g (t,y) - g (t,x)‖ ≤ δ := by
    have hx := site_mem (hn j) hk
    have hx' : x ∈ Icc (-1:ℝ) 2 :=
      ⟨(by norm_num : (-1:ℝ) ≤ 0).trans hx.1,hx.2.trans (by norm_num)⟩
    rw [← dist_eq_norm]
    apply le_of_lt (hc (x := (t,y)) ⟨ht,cell_subset (hn j) hk hy⟩ (y := (t,x)) ⟨ht,hx'⟩ ?_)
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Real.dist_eq]
    exact (cell_near hy).trans_lt (by linarith)
  have h2 := norm_setIntegral_le_of_norm_le_const
    (measure_lt_top spreadVol _) h1
  rw [hl] at h2
  have h3 : avg g t k - g (t,x) = (n j:ℝ) *
      ∫ y in cell (n j) k.val, (g (t,y) - g (t,x)) ∂spreadVol := by
    have hi : Integrable (fun y => g (t,y)) spreadVol :=
      (integrable_const ‖g‖).mono'
        (g.continuous.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun _ => g.norm_coe_le_norm _)
    rw [avg,integral_sub hi.integrableOn (integrable_const _),setIntegral_const,
      smul_eq_mul,hl,mul_sub,← mul_assoc,mul_inv_cancel₀ hn'.ne',one_mul]
  change |avg g t k - g (t,x)| ≤ δ
  rw [h3,← Real.norm_eq_abs,norm_mul,Real.norm_of_nonneg hn'.le]
  apply (mul_le_mul_of_nonneg_left h2 hn'.le).trans
  rw [mul_left_comm,mul_inv_cancel₀ hn'.ne',mul_one]

end LSV.ProductMeasure.Spread
