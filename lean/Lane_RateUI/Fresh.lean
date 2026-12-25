module

public import Lane_RateUI.Usual
public import Lane_Identification.ProductIncrement

@[expose] public section

/-! §7. Preservation of the event form of independence used in LSV.Statement.
The right-limit step for a *moving* increment uses bounded continuous tests
and continuity in the lower endpoint. It does not assume the raw filtration
is right continuous or that non-delayed prelimit drivers are Brownian. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

namespace Past

variable {Ω : Type} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {G F : Filtration I m}

open LSV.Identification
open scoped BoundedContinuousFunction

omit [IsFiniteMeasure P] in
lemma event_measure {A : Set Ω} (hA : MeasurableSet A) (B : Set Ω) :
    (∫ ω in B, oneA A ω ∂P) = (P (B ∩ A)).toReal := by
  rw [oneA,setIntegral_indicator hA,setIntegral_const,smul_eq_mul,mul_one,measureReal_def]

theorem Preserves.fresh (h : Preserves P G F) {s : I} {X : Ω → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hX : Measurable[G 1] X) (hx : Fresh P (G s) X μ) :
    Fresh P (F s) X μ := by
  intro A hA B hB
  let D := X ⁻¹' B
  have hd : MeasurableSet[G 1] D := hX hB
  have hd' := G.le 1 _ hd
  have hi := one_int (P:=P) hd'
  have hk : (fun _ => (μ B).toReal) =ᵐ[P] P[oneA D | G s] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (G.le s) hi
      (fun _ _ _ => (integrable_const _).integrableOn) ?_
      stronglyMeasurable_const.aestronglyMeasurable
    intro E he _
    rw [event_measure hd', setIntegral_const,smul_eq_mul,measureReal_def]
    exact (congrArg ENNReal.toReal (hx E he B hB)).trans (ENNReal.toReal_mul) |>.symm
  have he := hk.trans (h.ce s (oneA D) (stronglyMeasurable_const.indicator hd) hi).symm
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _)
    (ENNReal.mul_ne_top (measure_ne_top P A) (measure_ne_top μ B))).mp
  change (P (A ∩ D)).toReal = _
  rw [← event_measure hd',← setIntegral_condExp (F.le s) hi hA,
    ← integral_congr_ae (ae_restrict_of_ae he),setIntegral_const,smul_eq_mul,
    measureReal_def,ENNReal.toReal_mul]

omit [IsFiniteMeasure P] in
lemma fill_fresh {s : I} {X : Ω → ℝ} {μ : Measure ℝ} (hx : Fresh P (F s) X μ) :
    Fresh P.completion (fill P F s) (X ∘ forget P) μ := by
  rintro A' ⟨A,hA,he⟩ B hB
  have he' : A' ∩ X ⁻¹' B =ᵐ[P] A ∩ X ⁻¹' B := he.inter .rfl
  exact (measure_congr he').trans
    ((hx A hA B hB).trans (congrArg (· * μ B) (measure_congr he).symm))

omit [IsFiniteMeasure P] in
lemma fresh_restrict {s : I} {X : Ω → ℝ} {μ : Measure ℝ} (hx : Fresh P (F s) X μ)
    (hm : Measurable X) {E : Set Ω} (he : MeasurableSet[F s] E) :
    (P.restrict E).map X = P E • μ := by
  ext B hB
  rw [Measure.map_apply hm hB,Measure.restrict_apply (hm hB),
    inter_comm,hx E he B hB,smul_apply,smul_eq_mul]

section Right
variable {Q : Measure Ω} [IsProbabilityMeasure Q]

lemma continuous_test {X : I → Ω → ℝ} (hm : ∀ u, Measurable (X u))
    (hc : ∀ ω, Continuous fun u => X u ω) (s : I) (P : Measure Ω) [IsFiniteMeasure P]
    (g : ℝ →ᵇ ℝ) :
    Tendsto (fun u => ∫ ω, g (X u ω) ∂P) (𝓝[>] s) (𝓝 (∫ ω, g (X s ω) ∂P)) :=
  tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖)
    (Eventually.of_forall (fun u => (g.continuous.measurable.comp (hm u)).aestronglyMeasurable))
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => g.norm_coe_le_norm _)
    (integrable_const _) (Eventually.of_forall fun ω =>
      (g.continuous.comp (hc ω)).continuousWithinAt)

theorem fresh_right {s t : I} (hst : s < t)
    {X : I → Ω → ℝ} {μ : I → Measure ℝ} [∀ u, IsProbabilityMeasure (μ u)]
    (hm : ∀ u, Measurable (X u)) (hc : ∀ ω, Continuous fun u => X u ω)
    (hx : ∀ u ≤ t, Fresh Q (F u) (X u) (μ u)) :
    Fresh Q (F.rightCont s) (X s) (μ s) := by
  let : (𝓝[>] s).NeBot := nhdsGT_neBot_of_exists_gt ⟨t,hst⟩
  intro E hE
  have : IsFiniteMeasure (Q E • μ s) :=
    ⟨by simp [smul_apply]⟩
  have h : (Q.restrict E).map (X s) = Q E • μ s := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    rw [integral_map (hm s).aemeasurable g.continuous.aestronglyMeasurable,
      integral_smul_measure,← ((hx s hst.le).hasLaw (hm s)).map_eq,
      integral_map (hm s).aemeasurable g.continuous.aestronglyMeasurable,smul_eq_mul]
    refine tendsto_nhds_unique (continuous_test hm hc s (Q.restrict E) g)
      (((continuous_test hm hc s Q g).const_mul (Q E).toReal).congr' ?_)
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hst).filter_mono
      nhdsWithin_le_nhds] with u hu hut
    have hh := fresh_restrict (hx u hut.le) (hm u) (right_le (F:=F) hu E hE)
    have hl := ((hx u hut.le).hasLaw (hm u)).map_eq
    rw [← integral_map (hm u).aemeasurable g.continuous.aestronglyMeasurable,hl,
      ← integral_map (hm u).aemeasurable g.continuous.aestronglyMeasurable,hh,
      integral_smul_measure,smul_eq_mul]
  intro B hB
  have he := congrArg (fun p : Measure ℝ => p B) h
  simpa only [Measure.map_apply (hm s) hB,Measure.restrict_apply ((hm s) hB),
    inter_comm _ E,smul_apply,smul_eq_mul] using he

end Right
end Past
end LSV.RateControl
