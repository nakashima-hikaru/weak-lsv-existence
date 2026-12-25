/-
Section 4, independent geometric-band proof of the Young-kernel collapse.
The bounded observation parameter θ is an auxiliary bookkeeping coordinate
satisfying (1−θ)hR'=θ(1−h)Π'. Thus each row has the common positive ratio
M=θ/(1−θ). The conditional proof does not use the alternative Laplace-transform argument.
-/
module

public import Lane_Rigidity.BandExtension
public import Lane_Rigidity.BandRecovery
public import Lane_Rigidity.PairRigidity

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Young
open Rigidity
variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  [CompactSpace A] [PolishSpace A] {ν : Measure (Triple A)} [IsProbabilityMeasure ν]
  {r q : ProbabilityMeasure A} {a : C(A,ℝ)}

local instance : BorelSpace (ProbabilityMeasure A) := law_borel
local instance : PolishSpace (ProbabilityMeasure A) := law_polish

theorem Row.band_joint (h : Row ν r q a) : Band.Joint ν P Q := by
  intro f hf
  apply Band.extend _ hf
  intro g hg hg'
  rw [h.first,h.second]
  exact h.joint ⟨⟨g,hg⟩,hg'.bounds⟩

theorem Row.band_dirac (h : Row ν r q a) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1)
    (hr : ∀ᵐ x ∂(r : Measure A), 0 < a x ∧ a x < 1)
    (hq : ∀ᵐ x ∂(q : Measure A), 0 < a x ∧ a x < 1) :
    ValidRow a r q ∧ ν = Measure.dirac (centre a r q) := by
  have hi := h.interior ha hr hq
  have hb : ExactBias ν P Q (undoLevel ∘ a) meanLevel := by
    filter_upwards [hi] with z hz
    exact ⟨div_pos hz.1.1 (sub_pos.mpr hz.1.2),hz.2⟩
  have hset : Band.Setting ν P Q (undoLevel ∘ a) meanLevel :=
    ⟨fun _ => undoLevel_pos _,undoLevel_measurable.comp a.continuous.measurable,hb,h.band_joint⟩
  obtain ⟨m,hm,he,hd,hc⟩ := hset.collapse
  rw [h.first] at he
  rw [h.first,h.second] at hd hc
  change moment a r = ENNReal.ofReal m at he
  refine ⟨?_,?_⟩
  · unfold ValidRow
    rw [he]
    exact ⟨⟨ENNReal.ofReal_pos.mpr hm,ENNReal.ofReal_lt_top⟩,hd⟩
  · have heq : id =ᵐ[ν] (fun _ => centre a r q) := by
      filter_upwards [hc,hi] with z hz hz'
      refine Prod.ext (Subtype.ext hz.1) (Prod.ext (Subtype.ext hz.2.1) (Subtype.ext ?_))
      change theta z = (clipLevel (moment a r).toReal).val
      rw [he,ENNReal.toReal_ofReal hm.le,clipLevel_val hm,level]
      have hθ : theta z = m * (1-theta z) :=
        (div_eq_iff (sub_pos.mpr hz'.1.2).ne').mp hz.2.2
      apply (eq_div_iff (by linarith : 1+m ≠ 0)).mpr
      linarith
    simpa only [Measure.map_id,Measure.map_const,measure_univ,one_smul]
      using Measure.map_congr heq



end LSV.Young

namespace LSV.Young
open Rigidity
variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  [CompactSpace A] [PolishSpace A]
  {X : Type*} [MeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]
  {Z : ℕ → X → Triple A} {r q : X → ProbabilityMeasure A} {a : C(A,ℝ)}

local instance : BorelSpace (ProbabilityMeasure A) := law_borel
local instance : PolishSpace (ProbabilityMeasure A) := law_polish

/-- Every subsequence has a further subsequence with an a.e. limit
equal to the prescribed centre. The same proof recovers the
previously unknown finiteness and exact bias of the limiting row. -/
theorem OneSided.band_compact_rigidity [Nonempty A]
    (h : OneSided μ Z r q a) (hr : Measurable r) (hq : Measurable q)
    (hZ : ∀ n, Measurable (Z n)) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1)
    (hr' : ∀ᵐ x ∂μ, ∀ᵐ y ∂(r x : Measure A), 0 < a y ∧ a y < 1)
    (hq' : ∀ᵐ x ∂μ, ∀ᵐ y ∂(q x : Measure A), 0 < a y ∧ a y < 1) :
    (∀ᵐ x ∂μ, ValidRow a (r x) (q x)) ∧
      ∀ s : ℕ → ℕ, StrictMono s → ∃ t : ℕ → ℕ, StrictMono t ∧
        ∀ᵐ x ∂μ, Tendsto (fun j => Z (s (t j)) x) atTop (𝓝 (centre a (r x) (q x))) := by
  classical
  let p₀ : ProbabilityMeasure A := ⟨Measure.dirac (Classical.arbitrary A),by infer_instance⟩
  have : Nonempty (Triple A) := ⟨(p₀,p₀,clipLevel 1)⟩
  let : MetricSpace (Triple A) := metrizableSpaceMetric _
  have hlim (s : ℕ → ℕ) (hs : StrictMono s) :
      (∀ᵐ x ∂μ, ValidRow a (r x) (q x)) ∧
      ∃ t : ℕ → ℕ, StrictMono t ∧
        ∀ᵐ x ∂μ, Tendsto (fun j => Z (s (t j)) x) atTop (𝓝 (centre a (r x) (q x))) := by
    obtain ⟨t,K,ht,hK,hs'⟩ := extract_pair μ (hr.prodMk hq) (Z ∘ s) (fun i => hZ (s i))
    have : IsMarkovKernel K := hK
    have hrow := ae_of_ae_map (hr.prodMk hq).aemeasurable
      (((h.comp hs).comp ht).pair_rows hr hq hs')
    have hc : ∀ᵐ x ∂μ, ValidRow a (r x) (q x) ∧
        K (r x,q x) = Measure.dirac (centre a (r x) (q x)) := by
      filter_upwards [hrow,hr',hq'] with x hx hx' hx''
      exact hx.band_dirac ha hx' hx''
    have hd := hc.mono (fun _ hx => hx.2)
    obtain ⟨u,hu,h₀⟩ := (hs'.metric (hr.prodMk hq) (fun i => hZ (s (t i)))
      (centre_measurable a measurable_fst measurable_snd) hd).exists_seq_tendsto_ae
    exact ⟨hc.mono (fun _ hx => hx.1),t ∘ u,ht.comp hu,h₀⟩
  exact ⟨(hlim id strictMono_id).1,fun s hs => (hlim s hs).2⟩

end LSV.Young
