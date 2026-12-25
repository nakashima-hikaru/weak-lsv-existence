module

public import Lane_RateUI.Predictable
public import LSV.GridJointEval

@[expose] public section

/-! Càdlàg left and current nodes agree off a product-null set. This
justifies changing the node only in the dt tests, not at stopping times. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

namespace Dyadic

lemma isolated {t : I} {s : Set I} (h : ∀ᶠ y in 𝓝[<] t, y ∉ s) :
    𝓝[s ∩ Iio t] t = ⊥ := by
  rw [← empty_mem_iff_bot]
  have h' := h.filter_mono (nhdsWithin_mono t (inter_subset_right (s:=s) (t:=Iio t)))
  filter_upwards [h',self_mem_nhdsWithin] with y h1 h2
  exact False.elim (h1 h2.1)

lemma countable_left (f : I → ℝ) (hf : IsCadlag f) :
    {t | Function.leftLim f t ≠ f t}.Countable := by
  let J (s : Set I) := {t ∈ s | 𝓝[s ∩ Iio t] t = ⊥}
  have hc (q : ℚ) : (J {t | (q:ℝ) < f t} ∪ J {t | f t < (q:ℝ)}).Countable :=
    countable_setOfPred_isolated_left_within.union countable_setOfPred_isolated_left_within
  apply (Set.countable_iUnion hc).mono
  intro t ht
  have hd := hf.tendsto_nhdsLT_leftLim t
  rcases lt_or_gt_of_ne ht with h|h
  · obtain ⟨q,h1,h2⟩ := exists_rat_btwn h
    exact Set.mem_iUnion.mpr ⟨q, Or.inl ⟨h2,isolated ((hd.eventually (gt_mem_nhds h1)).mono
      (fun _ hy => not_lt_of_ge hy.le))⟩⟩
  · obtain ⟨q,h1,h2⟩ := exists_rat_btwn h
    exact Set.mem_iUnion.mpr ⟨q, Or.inr ⟨h1,isolated ((hd.eventually (lt_mem_nhds h2)).mono
      (fun _ hy => not_lt_of_ge hy.le))⟩⟩

abbrev time (s : ℝ) : I := projIcc 0 1 zero_le_one s

lemma time_meas : Measurable time := (show Continuous time from continuous_projIcc).measurable

lemma time_coe (t : I) : time t = t := by rw [time,projIcc_of_mem zero_le_one t.property]

lemma left_ae (x : SkorokhodD01) :
    ∀ᵐ t ∂dt₁, Function.leftLim x (time t) = x (time t) := by
  have hc := countable_left x ((isCadlagOnIcc_iff_isCadlag _).mp x.cadlag)
  have he : ∀ᵐ t ∂(volume : Measure ℝ),
      t ∉ Subtype.val '' {s | Function.leftLim x s ≠ x s} := by
    apply ae_iff.mpr
    apply measure_mono_null _ ((hc.image ((↑) : I → ℝ)).measure_zero (volume : Measure ℝ))
    intro t ht
    exact Classical.not_not.mp ht
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem measurableSet_Ioc] with t ht hi
  by_contra h
  apply ht
  exact ⟨time t,h,by rw [time,projIcc_of_mem zero_le_one (Ioc_subset_Icc_self hi)]⟩

variable {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration I m}
    {X : Ω → SkorokhodD01}

lemma path_left (ha : ∀ t : I, Measurable[ℱ t] (fun ω => X ω t)) :
    Measurable[ℱ.predictable] (fun p : I × Ω => Function.leftLim (X p.2) p.1) :=
  (left_predictable (X:=fun t ω => X ω t) ha
    (fun ω => (isCadlagOnIcc_iff_isCadlag _).mp (X ω).cadlag)).measurable

lemma pred_le (ℱ : Filtration I m) :
    ℱ.predictable ≤ (inferInstance : MeasurableSpace (I × Ω)) := by
  apply MeasurableSpace.generateFrom_le
  rintro _ (⟨A,hA,rfl⟩|⟨i,A,hA,rfl⟩)
  · exact (measurableSet_singleton _).prod (ℱ.le _ _ hA)
  · exact measurableSet_Ioi.prod (ℱ.le _ _ hA)

lemma pred_real {E : Type*} [MeasurableSpace E] {f : I × Ω → E}
    (hf : Measurable[ℱ.predictable] f) :
    Measurable (fun p : Ω × ℝ => f (time p.2,p.1)) :=
  (hf.mono (pred_le ℱ) le_rfl).comp ((time_meas.comp measurable_snd).prodMk measurable_fst)

lemma left_ae_prod (P : Measure Ω) (hx : Measurable X)
    (ha : ∀ t : I, Measurable[ℱ t] (fun ω => X ω t)) :
    ∀ᵐ p ∂P.prod dt₁, Function.leftLim (X p.1) (time p.2) = X p.1 (time p.2) := by
  have hm := pred_real (path_left ha)
  have hg := joint_eval_measurable.comp ((hx.comp measurable_fst).prodMk
    (time_meas.comp measurable_snd))
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm hg)).2
    (Eventually.of_forall fun ω => left_ae (X ω))

end Dyadic
end LSV.RateControl
