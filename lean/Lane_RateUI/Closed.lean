module

public import Lane_RateUI.Past

@[expose] public section

/-! From bounded continuous multipliers to all raw past events. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.Glue
open scoped BoundedContinuousFunction
namespace Past

section
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
  {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

lemma closed_zero (hf : Integrable f P) {X : Ω → E} (hx : Measurable X)
    (hz : ∀ g : E →ᵇ ℝ, (∀ x, ‖g x‖ ≤ 1) → (∫ ω, g (X ω) * f ω ∂P) = 0)
    {D : Set E} (hd : IsClosed D) : (∫ ω in X ⁻¹' D, f ω ∂P) = 0 := by
  let δ : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hp (n : ℕ) : 0 < δ n := by unfold δ; positivity
  let g (n : ℕ) (x : E) : ℝ := thickenedIndicator (hp n) D x
  have hc (n : ℕ) : Continuous (g n) :=
    NNReal.continuous_coe.comp (thickenedIndicator (hp n) D).continuous
  have hb (n : ℕ) (x : E) : ‖g n x‖ ≤ 1 := by
    dsimp only [g]
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast thickenedIndicator_le_one (hp n) D x
  have he (n : ℕ) : (∫ ω, g n (X ω) * f ω ∂P) = 0 :=
    hz (BoundedContinuousFunction.ofNormedAddCommGroup _ (hc n) 1 (hb n)) (hb n)
  have hl := thickenedIndicator_tendsto_indicator_closure hp
    tendsto_one_div_add_atTop_nhds_zero_nat D
  rw [hd.closure_eq] at hl
  rw [← integral_indicator (hx hd.measurableSet)]
  have heq : Tendsto (fun n => ∫ ω, g n (X ω) * f ω ∂P) atTop (𝓝 0) :=
    tendsto_const_nhds.congr (fun n => (he n).symm)
  refine tendsto_nhds_unique ?_ heq
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
  · exact fun n => ((hc n).measurable.comp hx).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · exact hf.norm
  · refine fun n => Eventually.of_forall fun ω => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb n _)
  · refine Eventually.of_forall fun ω => ?_
    have h := ((NNReal.continuous_coe.tendsto _).comp (tendsto_pi_nhds.1 hl (X ω))).mul
      (tendsto_const_nhds (x:=f ω))
    by_cases hω : X ω ∈ D
    · simpa only [g,Function.comp_def,indicator_of_mem hω,NNReal.coe_one,one_mul,
        indicator_of_mem (mem_preimage.mpr hω)] using! h
    · simpa only [g,Function.comp_def,indicator_of_notMem hω,NNReal.coe_zero,zero_mul,
        indicator_of_notMem (show ω ∉ X ⁻¹' D from hω)] using! h
end


variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] (H : Stops Z)

namespace Stops

lemma joint_zero {P : Measure (joint Z)} {f : joint Z → ℝ} (hf : Integrable f P)
    (t : I) (hz : ∀ (ι : Type) [Fintype ι] (r : ι → I) (g : ((ι → ℝ) × Z) →ᵇ ℝ),
       (∀ x, ‖g x‖ ≤ 1) → (∫ ω, g (H.obs r t ω) * f ω ∂P) = 0)
    {A : Set (joint Z)} (hA : MeasurableSet[H.combined t] A) :
    (∫ ω in A, f ω ∂P) = 0 := by
  have hu : (∫ ω, f ω ∂P) = 0 := by
    simpa using hz Unit (fun _ => t) 1 (by simp)
  refine MeasurableSpace.induction_on_inter (m:=H.combined t)
    (C:=fun A _ => (∫ ω in A, f ω ∂P) = 0) rfl (H.piCyl t) (by simp) ?_ ?_ ?_ A hA
  · rintro _ ⟨ι,hι,r,D,hD,rfl⟩
    exact closed_zero hf (H.obs_meas r t) (hz ι r) hD
  · intro B hm h0
    rw [setIntegral_compl (H.combined.le t B hm) hf,hu,h0,sub_self]
  · intro B hd hm hh
    rw [integral_iUnion (fun i => H.combined.le t (B i) (hm i)) hd hf.integrableOn]
    simp [hh]

end Stops
end Past
end LSV.RateControl
