/- Forward-window auxiliary proof.
   Its use in the main proof is restricted to the upper bound for the narrowly continuous
   cumulative functions in §8, not to the full Radon assertion in §3. -/
/-
Section 2: convergence in measure for a finite Borel measure written as the
sum of an absolutely continuous and a singular part. The base may have
infinite measure. In particular the statement applies to parabolic kernels.
-/
module

public import Lane_Product.Legacy.SingularSmoothing
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace LSV.ProductMeasure.Smoothing
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure E}
  [μ.IsAddRightInvariant] [SFinite μ]
  {ξ : Measure E} [IsFiniteMeasure ξ] {f : E → ℝ}

def density (μ : Measure E) (f : E → ℝ) : Measure E :=
  μ.withDensity fun x => ENNReal.ofReal (f x)

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] [μ.IsAddRightInvariant] [SFinite μ] in
theorem density_mass (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x) :
    density μ f univ = ENNReal.ofReal (∫ x, f x ∂μ) := by
  rw [density,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hn)]

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] [μ.IsAddRightInvariant] [SFinite μ] in
theorem density_finite (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x) :
    IsFiniteMeasure (density μ f) :=
  ⟨(density_mass hf hn).trans_lt ENNReal.ofReal_lt_top⟩

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] [μ.IsAddRightInvariant] [SFinite μ] in
theorem in_measure_of_L1 {F : ℕ → E → ℝ} {g : E → ℝ}
    (h : ∀ j, Integrable (F j - g) μ)
    (ht : Tendsto (fun j => ∫ x, ‖F j x - g x‖ ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ F atTop g := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have hr := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  rw [ENNReal.ofReal_zero] at hr
  exact hr.congr' (Eventually.of_forall fun j => by
    dsimp only [Function.comp_apply]
    rw [eLpNorm_one_eq_lintegral_eNorm (h j).aestronglyMeasurable]; exact ofReal_integral_norm_eq_lintegral_eNorm (h j))

namespace Mollifier
variable (k : Mollifier μ)

omit [BorelSpace E] [SecondCountableTopology E] [μ.IsAddRightInvariant] [SFinite μ] in
theorem probability (j : ℕ) : IsProbabilityMeasure (density μ (k.K j)) :=
  ⟨by rw [density_mass (k.integrable j) (k.nonneg j),k.unit j,ENNReal.ofReal_one]⟩

omit [BorelSpace E] [SecondCountableTopology E] [μ.IsAddRightInvariant] [SFinite μ] in
theorem taper : Shrinks (fun j => density μ (k.K j)) := by
  intro δ hδ
  filter_upwards [k.shrinks.eventually (gt_mem_nhds hδ)] with j hj
  rw [density,ae_withDensity_iff (k.measurable j).ennreal_ofReal]
  exact Eventually.of_forall fun x hx => lt_of_not_ge fun h =>
    hx (by rw [k.supp j x (hj.trans_le h), ENNReal.ofReal_zero])

variable [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]

omit [SecondCountableTopology E] [μ.IsAddRightInvariant] [SFinite μ] [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] in
theorem swap (j : ℕ) (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) :
    smooth (density μ f) (k.K j) = smooth (density μ (k.K j)) f := by
  funext x
  unfold smooth density
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (k.measurable j).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hn _),ENNReal.toReal_ofReal (k.nonneg j _),smul_eq_mul]
  rw [← integral_sub_left_eq_self (fun t => f t * k.K j (x-t)) μ x]
  simp_rw [sub_sub_cancel,mul_comm]

theorem density_L1 (hm : Measurable f) (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x) :
    Tendsto (fun j => ∫ x, ‖smooth (density μ f) (k.K j) x - f x‖ ∂μ) atTop (𝓝 0) := by
  let hp : ∀ j, IsProbabilityMeasure (density μ (k.K j)) := k.probability
  simp_rw [k.swap _ hm hn]
  exact smooth_L1 k.taper hm hf

/-- Finite-measure form of the last paragraph of §2. -/
theorem convolution [ProperSpace E] [ξ.InnerRegularCompactLTTop] (hs : μ.MutuallySingular ξ)
    (hm : Measurable f) (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x) :
    TendstoInMeasure μ (fun j => smooth (density μ f + ξ) (k.K j)) atTop f := by
  let hi := density_finite hf hn
  have ha (j : ℕ) := translation_joint (density μ f) (k.measurable j) (k.integrable j)
  have hb (j : ℕ) := translation_joint ξ (k.measurable j) (k.integrable j)
  have hc : TendstoInMeasure μ (fun j => smooth (density μ f) (k.K j)) atTop f :=
    in_measure_of_L1 (fun j => (ha j).integral_prod_left.sub hf) (k.density_L1 hm hf hn)
  rw [tendstoInMeasure_iff_norm] at hc ⊢
  intro ε hε
  have hd := (tendstoInMeasure_iff_norm.mp (k.singular hs)) (ε/2) (half_pos hε)
  have ht := (hc (ε/2) (half_pos hε)).add hd
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) ?_
  intro j
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [(ha j).prod_right_ae,(hb j).prod_right_ae] with x hx hy
  intro hx'
  change ε ≤ ‖smooth (density μ f + ξ) (k.K j) x - f x‖ at hx'
  have he : smooth (density μ f + ξ) (k.K j) x =
      smooth (density μ f) (k.K j) x + smooth ξ (k.K j) x :=
    integral_add_measure hx hy
  rw [he,add_sub_right_comm] at hx'
  by_contra h
  simp only [mem_union,mem_ofPred_eq, sub_zero, not_or,not_le] at h
  exact (not_lt_of_ge hx') ((norm_add_le _ _).trans_lt
    ((add_lt_add h.1 h.2).trans_eq (add_halves ε)))

end Mollifier
end LSV.ProductMeasure.Smoothing
