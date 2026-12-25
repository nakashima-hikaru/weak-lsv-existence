/-
Theorem 4.1. Uses the auxiliary rigidity construction. The conditioning in
PairRigidity on just the pair of limiting laws removes all restrictions
on the original finite measure space. In the final conclusion the
metric realization is arbitrary. Taking any weak-topology homeomorphism to
a metric space gives exactly the advertised convergence in that metric.
-/
module

public import Lane_Rigidity.Input41
public import Lane_Rigidity.PairRigidity

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Young
open Rigidity

local instance : BorelSpace (ProbabilityMeasure I) := law_borel
local instance : PolishSpace (ProbabilityMeasure I) := law_polish

def unpack (p : range pack) : ProbabilityMeasure V := Classical.choose p.property

theorem pack_unpack (p : range pack) : pack (unpack p) = p.val :=
  Classical.choose_spec p.property

theorem unpack_pack (p : ProbabilityMeasure V) :
    unpack ⟨pack p,mem_range_self p⟩ = p := by
  apply Subtype.ext
  apply embed_measurable.map_injective
  exact congrArg ProbabilityMeasure.toMeasure (pack_unpack ⟨pack p,mem_range_self p⟩)

theorem unpack_continuous : Continuous unpack := by
  apply continuous_iff_seqContinuous.mpr
  intro u p hu
  apply unpack_weak
  simp only [Function.comp_def,pack_unpack]
  exact (continuous_subtype_val.tendsto p).comp hu

/-- This avoids presupposing a Borel identification on the noncompact
law space. Its measurable realization is obtained through the compact one. -/
theorem sample_measurable {X T : Type*} [MeasurableSpace X] [MetricSpace T]
    {p : X → ProbabilityMeasure V} (hp : Measurable p) (φ : C(ProbabilityMeasure V,T)) :
    StronglyMeasurable (fun x => φ (p x)) := by
  have hm : Measurable (fun x => (⟨pack (p x),mem_range_self _⟩ : range pack)) :=
    (pack_measurable.comp hp).subtype_mk
  have hc := (φ.continuous.comp unpack_continuous).stronglyMeasurable.comp_measurable hm
  simpa only [Function.comp_def,unpack_pack] using hc

theorem unpack_moment {m : ℝ} {u : ℕ → ℝ} (hm : 0 < m) (hu : ∀ i, 0 < u i)
    (h : Tendsto (fun n => clipLevel (u n)) atTop (𝓝 (clipLevel m))) :
    Tendsto u atTop (𝓝 m) := by
  have hl := (continuous_subtype_val.tendsto _).comp h
  change Tendsto (fun n => (clipLevel (u n)).val) atTop (𝓝 (clipLevel m).val) at hl
  simp_rw [fun n => clipLevel_val (hu n),clipLevel_val hm] at hl
  have hf := hl.div (tendsto_const_nhds.sub hl) (sub_pos.mpr (level_mem hm).2).ne'
  simp_rw [level_inverse hm] at hf
  exact hf.congr' (Eventually.of_forall fun n => level_inverse (hu n))

variable {X : Type*} [MeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]
  {p q : ℕ → X → ProbabilityMeasure V} {r s : X → ProbabilityMeasure V}

/-- The same subsubsequence converges in all three coordinates. -/
theorem Input41.subsequence (h : Input41 μ p q r s) :
    (∀ᵐ x ∂μ, sizeBiased (r x) (s x)) ∧
    ∀ i : ℕ → ℕ, StrictMono i → ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => p (i (k n)) x) atTop (𝓝 (r x)) ∧
        Tendsto (fun n => q (i (k n)) x) atTop (𝓝 (s x)) ∧
        Tendsto (fun n => (rawMoment (p (i (k n)) x)).toReal) atTop
          (𝓝 (rawMoment (r x)).toReal) := by
  obtain ⟨hv,hs⟩ := h.compact.compact_rigidity
    (pack_measurable.comp h.mr) (pack_measurable.comp h.ms)
    (fun j => rawTriple_measurable (h.mp j) (h.mq j)) (fun x => x.property)
    (Eventually.of_forall (fun _ => packed_interior _))
    (Eventually.of_forall (fun _ => packed_interior _))
  have he : ∀ᵐ x ∂μ, sizeBiased (r x) (s x) := hv.mono (fun _ hx => unpack_row hx)
  refine ⟨he,?_⟩
  intro i hi
  obtain ⟨k,hk,ht⟩ := hs i hi
  refine ⟨k,hk,?_⟩
  filter_upwards [he,ht,ae_all_iff.mpr h.exactRow] with x hx hx' hz
  change Tendsto _ _ (𝓝 (centre unitHeight (pack (r x)) (pack (s x)))) at hx'
  rw [← rawTriple_eq] at hx'
  refine ⟨unpack_weak hx'.fst_nhds,unpack_weak hx'.snd_nhds.fst_nhds,?_⟩
  apply unpack_moment (ENNReal.toReal_pos hx.1.1.ne' hx.1.2.ne) _ hx'.snd_nhds.snd_nhds
  exact fun n => ENNReal.toReal_pos (hz (i (k n))).1.1.ne' (hz (i (k n))).1.2.ne

/-- Theorem 4.1. The full raw-level statement: no lower or upper uniform
bound on the means of the approximants, no domination of the Young pair by
the barycentric product, and both raw weak-topology conclusions. -/
theorem rigidity_4_1 (h : Input41 μ p q r s) :
    (∀ᵐ x ∂μ, sizeBiased (r x) (s x)) ∧
    TendstoInMeasure μ (fun j x => (rawMoment (p j x)).toReal) atTop
      (fun x => (rawMoment (r x)).toReal) ∧
    ∀ (T : Type) [MetricSpace T] (φ : C(ProbabilityMeasure V,T)),
      TendstoInMeasure μ (fun j x => φ (p j x)) atTop (fun x => φ (r x)) ∧
      TendstoInMeasure μ (fun j x => φ (q j x)) atTop (fun x => φ (s x)) := by
  obtain ⟨hv,hs⟩ := h.subsequence
  refine ⟨hv,?_,?_⟩
  · apply (exists_seq_tendstoInMeasure_atTop_iff
      (fun j => (rawMoment_measurable.comp (h.mp j)).ennreal_toReal.aestronglyMeasurable)).mpr
    intro i hi
    obtain ⟨k,hk,ht⟩ := hs i hi
    exact ⟨k,hk,ht.mono (fun _ hx => hx.2.2)⟩
  · intro T _ φ
    constructor
    · apply (exists_seq_tendstoInMeasure_atTop_iff
        (fun j => (sample_measurable (h.mp j) φ).aestronglyMeasurable)).mpr
      intro i hi
      obtain ⟨k,hk,ht⟩ := hs i hi
      exact ⟨k,hk,ht.mono (fun x hx => (φ.continuous.tendsto (r x)).comp hx.1)⟩
    · apply (exists_seq_tendstoInMeasure_atTop_iff
        (fun j => (sample_measurable (h.mq j) φ).aestronglyMeasurable)).mpr
      intro i hi
      obtain ⟨k,hk,ht⟩ := hs i hi
      exact ⟨k,hk,ht.mono (fun x hx => (φ.continuous.tendsto (s x)).comp hx.2.1)⟩

end LSV.Young
