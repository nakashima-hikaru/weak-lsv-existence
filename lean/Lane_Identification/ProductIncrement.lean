module

public import Lane_Identification.Increment

@[expose] public section

/-!
# Extension past the finite horizon: filtration-level tensorization

If the two factors of an independent product each have a fresh increment,
their sum has the convolution law, independently of the product of the
two past sigma algebras. In particular a finite-basis Brownian motion can
be continued without discarding any of the original past.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open scoped ENNReal NNReal

namespace LSV.Identification

variable {α β : Type} {F : MeasurableSpace α} {G : MeasurableSpace β}
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β] {P : Measure α} {Q : Measure β}
    {X : α → ℝ} {Y : β → ℝ} {μ ν : Measure ℝ}

/-- Fresh with respect to a specified past sigma algebra. -/
def Fresh (P : Measure α) (F : MeasurableSpace α) (X : α → ℝ) (μ : Measure ℝ) : Prop :=
  ∀ E, MeasurableSet[F] E → ∀ D, MeasurableSet D → P (E ∩ X ⁻¹' D) = P E * μ D

lemma Fresh.hasLaw [IsProbabilityMeasure P] (h : Fresh P F X μ) (hx : Measurable X) :
    HasLaw X μ P := by
  refine ⟨hx.aemeasurable,Measure.ext fun D hD => ?_⟩
  rw [Measure.map_apply hx hD]
  simpa only [univ_inter,measure_univ,one_mul] using h univ MeasurableSet.univ D hD

lemma Fresh.indep [IsProbabilityMeasure P] (h : Fresh P F X μ) :
    Indep (.comap X inferInstance) F P := by
  apply Indep.symm
  rw [Indep_iff]
  intro E D₀ hE hD₀
  obtain ⟨D,hD,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hD₀
  rw [h E hE D hD]
  have hu := h univ MeasurableSet.univ D hD
  rw [univ_inter,measure_univ,one_mul] at hu
  rw [hu]

lemma fresh_of_indep (hx : Measurable X) (hl : HasLaw X μ P)
    (h : Indep (.comap X inferInstance) F P) : Fresh P F X μ := by
  intro E hE D hD
  rw [(Indep_iff _ _ _).mp h.symm E _ hE
    (MeasurableSpace.measurableSet_comap.mpr ⟨D,hD,rfl⟩),
    ← Measure.map_apply hx hD,hl.map_eq]

theorem brownian_fresh {S : Basis} {T s t : ℝ} {W : Proc S ℝ}
    (hw : IsBrownian S T W) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Fresh S.P (S.F s) (W t - W s) (gaussianReal 0 (t-s).toNNReal) := by
  intro E hE D hD
  change S.P (E ∩ {ω | W t ω - W s ω ∈ D}) = _
  simpa only [mul_one] using hw.2.2 s t hs hst ht E hE D hD

lemma fresh_prod_restrict [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure ν]
    (hx : Measurable X) (hy : Measurable Y)
    (h : Fresh P F X μ) (k : Fresh Q G Y ν)
    {E : Set α} {D : Set β} (hE : MeasurableSet[F] E) (hD : MeasurableSet[G] D) :
    ((P.prod Q).restrict (E ×ˢ D)).map (Prod.map X Y) =
      (P E * Q D) • (μ.prod ν) := by
  rw [← Measure.prod_restrict,← Measure.map_prod_map _ _ hx hy]
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.prod_prod,Measure.map_apply hx hA,Measure.map_apply hy hB,
    Measure.restrict_apply (hx hA),Measure.restrict_apply (hy hB),
    Set.inter_comm _ E,Set.inter_comm _ D,h _ hE _ hA,k _ hD _ hB,
    smul_apply,Measure.prod_prod,smul_eq_mul]
  ac_rfl

lemma fresh_sum_restrict [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure ν]
    (hx : Measurable X) (hy : Measurable Y)
    (h : Fresh P F X μ) (k : Fresh Q G Y ν)
    {E : Set α} {D : Set β} (hE : MeasurableSet[F] E) (hD : MeasurableSet[G] D) :
    ((P.prod Q).restrict (E ×ˢ D)).map (fun p => X p.1 + Y p.2) =
      (P E * Q D) • (Measure.conv μ ν) := by
  have hs : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  change Measure.map ((fun p : ℝ × ℝ => p.1 + p.2) ∘ Prod.map X Y) _ = _
  rw [← Measure.map_map hs (hx.prodMap hy),fresh_prod_restrict hx hy h k hE hD,
    Measure.map_smul _ hs.aemeasurable]
  rfl

theorem Fresh.prod_add [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure ν]
    (h : Fresh P F X μ) (k : Fresh Q G Y ν)
    (hF : F ≤ mα) (hG : G ≤ mβ) (hx : Measurable[mα] X) (hy : Measurable[mβ] Y) :
    Fresh (P.prod Q) (F.prod G) (fun p => X p.1 + Y p.2) (Measure.conv μ ν) := by
  intro E hE D hD
  let Z := fun p : α × β => X p.1 + Y p.2
  have hz : Measurable[mα.prod mβ] Z :=
    (hx.comp (@measurable_fst _ _ mα mβ)).add (hy.comp (@measurable_snd _ _ mα mβ))
  have hfg := MeasurableSpace.prod_mono hF hG
  have he :
      ((P.prod Q).restrict (Z ⁻¹' D)).trim hfg =
        (Measure.conv μ ν D) • ((P.prod Q).trim hfg) := by
    refine @Measure.ext_prod _ _ F G _ _ _ (fun {A B} hA hB => ?_)
    rw [trim_measurableSet_eq hfg (hA.prod hB),Measure.restrict_apply' (hz hD),
      Set.inter_comm,← Measure.restrict_apply (s := A ×ˢ B) (hz hD),
      smul_apply,trim_measurableSet_eq hfg (hA.prod hB),
      ← Measure.map_apply hz hD]
    unfold Z
    rw [fresh_sum_restrict hx hy h k hA hB,smul_apply,Measure.prod_prod,
      smul_eq_mul,smul_eq_mul,mul_comm]
  have hh := congrArg (fun R : @Measure (α × β) (F.prod G) => R E) he
  rw [trim_measurableSet_eq hfg hE,Measure.restrict_apply' (hz hD),smul_apply,
    trim_measurableSet_eq hfg hE,smul_eq_mul,mul_comm] at hh
  exact hh

end LSV.Identification
