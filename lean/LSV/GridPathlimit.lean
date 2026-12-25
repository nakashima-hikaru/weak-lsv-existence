module

public import LSV.GridJumps
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section

/-!
# §7. Pathlimit on the product with the original driver
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace LSV.GridStop

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] [CompleteSpace Z]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {ℱ : (n : ℕ) → Filtration I (inferInstance : MeasurableSpace (Ω n))}
  {X : (n : ℕ) → Ω n → SkorokhodD01}
  {B : (n : ℕ) → Ω n → Z} {Q : ProbabilityMeasure Z}

/-- Law of each joint pair of grid and full base coordinates. -/
def jointLaw {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] (X' : Ω' → SkorokhodD01) (B' : Ω' → Z) :
    ProbabilityMeasure (SkorokhodD01 × Z) :=
  ⟨P'.map (fun ω ↦ (X' ω, B' ω)), inferInstance⟩

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] [CompleteSpace Z] in
lemma jointLaw_second (D : ∀ n, Dynamics (P n) (ℱ n) (X n))
    (hb : ∀ n, Measurable (B n)) (hq : ∀ n, (P n).map (B n) = (Q : Measure Z))
    (n : ℕ) : (jointLaw (P n) (X n) (B n)).map Prod.snd = Q := by
  apply Subtype.ext
  change ((P n).map (fun ω ↦ (X n ω,B n ω))).map Prod.snd = _
  rw [Measure.map_map measurable_snd ((D n).paths.prodMk (hb n))]
  exact hq n

lemma tight_joint (D : ∀ n, Dynamics (P n) (ℱ n) (X n)) (hui : RateUI D)
    (hb : ∀ n, Measurable (B n)) (hq : ∀ n, (P n).map (B n) = (Q : Measure Z)) :
    IsCompact (closure (Set.range fun n ↦ jointLaw (P n) (X n) (B n))) := by
  apply isCompact_closure_of_isTightMeasureSet
  apply IsTightMeasureSet.prodMk
  · apply (tight_grid D hui).subset
    rintro _ ⟨_,⟨_,⟨n,rfl⟩,rfl⟩,rfl⟩
    refine ⟨n, ?_⟩
    change (P n).map (X n) = ((P n).map (fun ω ↦ (X n ω,B n ω))).map Prod.fst
    rw [Measure.map_map measurable_fst ((D n).paths.prodMk (hb n))]
    rfl
  · apply (isTightMeasureSet_singleton (μ := (Q : Measure Z))).subset
    rintro _ ⟨_,⟨_,⟨n,rfl⟩,rfl⟩,rfl⟩
    exact congrArg Subtype.val (jointLaw_second D hb hq n)

/-- Joint extraction with the base path, strip constraint, and continuous
limit supported on [0,1]. The shrinking jump bound is separate from RateUI. -/
theorem pathlimit (D : ∀ n, Dynamics (P n) (ℱ n) (X n)) (hui : RateUI D)
    (hb : ∀ n, Measurable (B n)) (hq : ∀ n, (P n).map (B n) = (Q : Measure Z))
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hj : ∀ n, ∀ᵐ ω ∂P n, JumpsLE (h n) (X n ω)) :
    ∃ (ν : ProbabilityMeasure (SkorokhodD01 × Z)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun k ↦ jointLaw (P (φ k)) (X (φ k)) (B (φ k)))
        atTop (𝓝 ν) ∧ ν.map Prod.snd = Q ∧
      ∀ᵐ z ∂(ν : Measure (SkorokhodD01 × Z)), Continuous z.1 ∧
        ∀ t : I, z.1 t ∈ Icc (0:ℝ) 1 := by
  let μ := fun n ↦ jointLaw (P n) (X n) (B n)
  obtain ⟨ν, -, φ, hφ, hμ⟩ := (tight_joint D hui hb hq).tendsto_subseq
    (x := μ) (fun n ↦ subset_closure ⟨n, rfl⟩)
  refine ⟨ν, φ, hφ, hμ, ?_, ?_⟩
  · have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ continuous_snd
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n ↦ (jointLaw_second D hb hq (φ n)).symm))
  have hc : ∀ᵐ z ∂(ν : Measure (SkorokhodD01 × Z)), Continuous z.1 := by
    apply continuous_limit hμ (hh.comp hφ.tendsto_atTop)
    intro n
    exact (ae_map_iff ((D (φ n)).paths.prodMk (hb (φ n))).aemeasurable
      ((isClosed_jumps (h (φ n))).preimage continuous_fst).measurableSet).2 (hj (φ n))
  refine hc.and (ae_closed_of_eventually hμ (isClosed_strip_Icc 0 1) ?_)
  refine Eventually.of_forall fun n ↦ ?_
  exact (ae_map_iff ((D (φ n)).paths.prodMk (hb (φ n))).aemeasurable
    ((isClosed_strip_Icc 0 1).preimage continuous_fst).measurableSet).2 (D (φ n)).bounded

end LSV.GridStop
