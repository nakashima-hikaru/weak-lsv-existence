/- Forward-window auxiliary proof.
   Its use in the main proof is restricted to the upper bound for the narrowly continuous
   cumulative functions in §8, not to the full Radon assertion in §3. -/
/-
Section 2 and Lemma 3.1: integration against shrinking translation kernels
without a condition on aspect ratios or symmetry. The kernels need not have
densities for the L¹ part. Use the continuous action on L¹ of translations.
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.CompactOpen

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace LSV.ProductMeasure.Smoothing
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure E}
  [μ.IsAddRightInvariant] {f : E → ℝ}

def shift (t : E) : C(E,E) :=
  ⟨fun x => x-t,continuous_id.sub continuous_const⟩

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem shift_continuous : Continuous (shift : E → C(E,E)) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_snd.sub continuous_fst)

omit [SecondCountableTopology E] in
theorem translated_L1 [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]
    (hf : Integrable f μ) :
    Tendsto (fun t => ∫ x, ‖f (x-t)-f x‖ ∂μ) (𝓝 (0:E)) (𝓝 0) := by
  let u := hf.toL1 f
  have hp (t : E) : MeasurePreserving (shift t) μ μ := measurePreserving_sub_right μ t
  let U : E → E →₁[μ] ℝ := fun t => Lp.compMeasurePreserving (shift t) (hp t) u
  have hc : Continuous U :=
    continuous_const.compMeasurePreservingLp shift_continuous hp ENNReal.one_ne_top
  have hU (t : E) : U t =ᵐ[μ] (fun x => f (x-t)) :=
    (Lp.coeFn_compMeasurePreserving u (hp t)).trans
      ((hp t).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toL1)
  have ht := tendsto_iff_dist_tendsto_zero.mp (hc.tendsto 0)
  refine ht.congr' (Eventually.of_forall fun t => ?_)
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [hU t,hU 0] with x hx hx'
  rw [hx,hx',sub_zero,dist_eq_norm]

variable [SFinite μ]

/-- Integrability of a translated integrand relative to a finite law of
translations, with the original variable integrated against Haar measure. -/
theorem translation_joint (ν : Measure E) [IsFiniteMeasure ν]
    (hm : Measurable f) (hf : Integrable f μ) :
    Integrable (fun p : E × E => f (p.1-p.2)) (μ.prod ν) := by
  have h := hm.comp (measurable_fst.sub measurable_snd)
  apply (integrable_prod_iff' h.aestronglyMeasurable).mpr
  constructor
  · exact Eventually.of_forall fun t =>
      (measurePreserving_sub_right μ t).integrable_comp_of_integrable hf
  · have he (t : E) : (∫ x, ‖f (x-t)‖ ∂μ) = ∫ x, ‖f x‖ ∂μ :=
      integral_sub_right_eq_self (fun x => ‖f x‖) t
    simpa only [Function.comp_apply,Pi.sub_apply,he] using!
      (integrable_const (μ := ν) (∫ x, ‖f x‖ ∂μ))

theorem translation_difference (ν : Measure E) [IsProbabilityMeasure ν]
    (hm : Measurable f) (hf : Integrable f μ) :
    Integrable (fun p : E × E => ‖f (p.1-p.2)-f p.1‖) (μ.prod ν) := by
  have hi : Integrable (fun p : E × E => f p.1) (μ.prod ν) := hf.comp_fst ν
  exact ((translation_joint ν hm hf).sub hi).norm

/-- Kernels can be anisotropic and one-sided. -/
def Shrinks (ν : ℕ → Measure E) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ᵐ t ∂ν j, dist t 0 < δ

variable [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]
  {ν : ℕ → Measure E} [∀ j, IsProbabilityMeasure (ν j)]

/-- Local oscillation term in the proof of (3.4), integrated in the centre. -/
theorem averaged_oscillation (hs : Shrinks ν) (hm : Measurable f) (hf : Integrable f μ) :
    Tendsto (fun j => ∫ x, ∫ t, ‖f (x-t)-f x‖ ∂ν j ∂μ) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hbound⟩ :=
    Metric.eventually_nhds_iff.mp ((translated_L1 hf).eventually (gt_mem_nhds (half_pos hε)))
  filter_upwards [hs δ hδ] with j hj
  have hi := translation_difference (ν j) hm hf
  rw [integral_integral_swap (f := fun x t => ‖f (x-t)-f x‖) hi, Real.dist_eq,sub_zero]
  rw [abs_of_nonneg (integral_nonneg (fun t => integral_nonneg (fun x => norm_nonneg _)))]
  have he : (∫ t, ∫ x, ‖f (x-t)-f x‖ ∂μ ∂ν j) ≤ ∫ _t, ε/2 ∂ν j :=
    integral_mono_ae hi.integral_prod_right (integrable_const _)
      (hj.mono fun _ ht => (hbound ht).le)
  simpa using he.trans_lt (by simpa using half_lt_self hε)

def smooth (ν : Measure E) (f : E → ℝ) (x : E) := ∫ t, f (x-t) ∂ν

/-- Section 2: convergence of the absolutely continuous part in L¹. -/
theorem smooth_L1 (hs : Shrinks ν) (hm : Measurable f) (hf : Integrable f μ) :
    Tendsto (fun j => ∫ x, ‖smooth (ν j) f x - f x‖ ∂μ) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (averaged_oscillation hs hm hf) (fun _ => integral_nonneg fun _ => norm_nonneg _)
  intro j
  have hj := translation_joint (ν j) hm hf
  apply integral_mono_ae (hj.integral_prod_left.sub hf).norm
    (translation_difference (ν j) hm hf).integral_prod_left
  filter_upwards [hj.prod_right_ae] with x hx
  have h := norm_integral_le_integral_norm (μ := ν j) (fun t => f (x-t)-f x)
  rw [integral_sub hx (integrable_const _),integral_const,probReal_univ,one_smul] at h
  exact h

end LSV.ProductMeasure.Smoothing
