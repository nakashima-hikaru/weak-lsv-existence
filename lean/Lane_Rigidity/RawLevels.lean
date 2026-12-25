/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
Positive levels, compactification h(v), and lifting weak convergence
back to the raw level space. The open-set Portmanteau test is used
in both directions; no uniform integrability of v is assumed.
-/
module

public import Lane_Rigidity.CompactRigidity
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace Topology
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Young
open Rigidity

abbrev V := Set.Ioi (0 : ℝ)
def value (v : V) : ℝ := v
def unitHeight : C(I,ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
def embed (v : V) : I :=
  ⟨level v, (level_mem v.property).1.le, (level_mem v.property).2.le⟩

theorem embed_continuous : Continuous embed := by
  exact (continuous_subtype_val.div (continuous_const.add continuous_subtype_val)
    (fun x : V => ne_of_gt (add_pos zero_lt_one x.property))).subtype_mk _

theorem embed_inverse (v : V) : undoLevel (unitHeight (embed v)) = value v :=
  undoLevel_level v.property

theorem embed_topological : IsEmbedding embed := by
  let g : V → Set.Ioo (0 : ℝ) 1 := fun v => ⟨level v,level_mem v.property⟩
  let f : Set.Ioo (0 : ℝ) 1 → V := fun u =>
    ⟨u.val/(1-u.val),div_pos u.property.1 (sub_pos.mpr u.property.2)⟩
  have hf : Continuous f := (continuous_subtype_val.div
    (continuous_const.sub continuous_subtype_val)
    (fun x : Set.Ioo (0:ℝ) 1 => (sub_pos.mpr x.property.2).ne')).subtype_mk _
  have hg : Continuous g := (continuous_subtype_val.comp embed_continuous).subtype_mk _
  have hi : Function.LeftInverse f g := fun v => Subtype.ext (level_inverse v.property)
  have he := IsEmbedding.subtypeVal.comp (hi.isEmbedding hf hg)
  exact IsEmbedding.of_comp embed_continuous continuous_subtype_val he

local instance : PolishSpace V := isOpen_Ioi.polishSpace

theorem embed_measurable : MeasurableEmbedding embed :=
  embed_continuous.measurableEmbedding embed_topological.injective

def pack (p : ProbabilityMeasure V) : ProbabilityMeasure I := p.map embed

theorem pack_measurable : Measurable pack :=
  ((Measure.measurable_map embed embed_measurable.measurable).comp
    measurable_subtype_coe).subtype_mk

theorem packed_interior (p : ProbabilityMeasure V) :
    ∀ᵐ u ∂(pack p : Measure I), 0 < unitHeight u ∧ unitHeight u < 1 := by
  unfold pack
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (μ := (p : Measure V)) (p := fun u => 0 < unitHeight u ∧ unitHeight u < 1)
    embed_measurable.measurable.aemeasurable (unitHeight.continuous.measurable measurableSet_Ioo)).mpr
  exact Eventually.of_forall fun v => level_mem v.property

theorem unpack_weak {p : ProbabilityMeasure V} {s : ℕ → ProbabilityMeasure V}
    (h : Tendsto (pack ∘ s) atTop (𝓝 (pack p))) : Tendsto s atTop (𝓝 p) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro G hG
  obtain ⟨H,hH,rfl⟩ := embed_topological.isInducing.isOpen_iff.mp hG
  have ht := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hH
  simpa only [Function.comp_apply,pack,
    ProbabilityMeasure.map_apply' _ embed_measurable.measurable.aemeasurable hH.measurableSet]
    using ht

def rawMoment (p : ProbabilityMeasure V) := ∫⁻ x, density value x ∂(p : Measure V)

theorem rawMoment_measurable : Measurable rawMoment :=
  (Measure.measurable_lintegral
    (show Measurable value from measurable_subtype_coe).ennreal_ofReal).comp
      measurable_subtype_coe

theorem moment_pack (p : ProbabilityMeasure V) :
    moment unitHeight (pack p) = rawMoment p := by
  unfold moment pack rawMoment
  erw [ProbabilityMeasure.toMeasure_map, lintegral_map
    (undoLevel_measurable.comp unitHeight.continuous.measurable).ennreal_ofReal
    embed_measurable.measurable]
  exact lintegral_congr fun v => congrArg ENNReal.ofReal (embed_inverse v)

theorem tilted_pack (p : ProbabilityMeasure V) :
    (pack p : Measure I).withDensity (density (undoLevel ∘ unitHeight)) =
      ((p : Measure V).withDensity (density value)).map embed := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply embed_measurable.measurable hs,
    withDensity_apply _ (embed_measurable.measurable hs)]
  unfold pack
  erw [ProbabilityMeasure.toMeasure_map,setLIntegral_map hs
    (undoLevel_measurable.comp unitHeight.continuous.measurable).ennreal_ofReal
    embed_measurable.measurable]
  exact lintegral_congr fun v => congrArg ENNReal.ofReal (embed_inverse v)

theorem unpack_row {p q : ProbabilityMeasure V} (h : ValidRow unitHeight (pack p) (pack q)) :
    (0 < rawMoment p ∧ rawMoment p < ⊤) ∧
      (p : Measure V).withDensity (density value) = rawMoment p • (q : Measure V) := by
  rw [ValidRow,moment_pack,tilted_pack] at h
  refine ⟨h.1,embed_measurable.map_injective ?_⟩
  rw [Measure.map_smul]
  · exact h.2
  · exact embed_measurable.measurable.aemeasurable

end LSV.Young
