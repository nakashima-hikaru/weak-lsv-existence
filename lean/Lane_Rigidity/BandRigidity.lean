/-
Theorem 4.1 of the accompanying paper. This proof uses the geometric-band
route, including all measurable sets, both marginals and the equality
case at zero mass. The inner proof does not appeal to the older PSD or
Laplace argument; the common outer compactification is reused.
-/
module

public import Lane_Rigidity.KernelRigidity
public import Lane_Rigidity.BandRoute

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Young
open Rigidity

local instance : BorelSpace (ProbabilityMeasure I) := law_borel
local instance : PolishSpace (ProbabilityMeasure I) := law_polish

section Laws

variable {X : Type*} [MeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]
  {p q : ℕ → X → ProbabilityMeasure V} {r s : X → ProbabilityMeasure V}

/-- The same subsubsequence converges in all three coordinates. -/
theorem Input41.band_subsequence (h : Input41 μ p q r s) :
    (∀ᵐ x ∂μ, sizeBiased (r x) (s x)) ∧
    ∀ i : ℕ → ℕ, StrictMono i → ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => p (i (k n)) x) atTop (𝓝 (r x)) ∧
        Tendsto (fun n => q (i (k n)) x) atTop (𝓝 (s x)) ∧
        Tendsto (fun n => (rawMoment (p (i (k n)) x)).toReal) atTop
          (𝓝 (rawMoment (r x)).toReal) := by
  obtain ⟨hv,hs⟩ := h.compact.band_compact_rigidity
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
theorem rigidity_4_1_bands (h : Input41 μ p q r s) :
    (∀ᵐ x ∂μ, sizeBiased (r x) (s x)) ∧
    TendstoInMeasure μ (fun j x => (rawMoment (p j x)).toReal) atTop
      (fun x => (rawMoment (r x)).toReal) ∧
    ∀ (T : Type) [MetricSpace T] (φ : C(ProbabilityMeasure V,T)),
      TendstoInMeasure μ (fun j x => φ (p j x)) atTop (fun x => φ (r x)) ∧
      TendstoInMeasure μ (fun j x => φ (q j x)) atTop (fun x => φ (s x)) := by
  obtain ⟨hv,hs⟩ := h.band_subsequence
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


end Laws

variable {X : Type*} [MeasurableSpace X]
variable {μ : Measure X} [IsFiniteMeasure μ]
  {Rj : ℕ → Kernel X V} [∀ j, IsMarkovKernel (Rj j)]
  {R PiLim : Kernel X V} [IsMarkovKernel R] [IsMarkovKernel PiLim]

/-- Section 4, including the literal a.e. quantifier over nonnegative
integrable weights and a measure identity valid simultaneously on all
Borel sets. The pair of prescribed kernels alone is conditioned on. -/
theorem kernel_rigidity_4_1_geometric
    (hm : ∀ j, ∀ᵐ x ∂μ, 0 < firstMoment (Rj j) x ∧ firstMoment (Rj j) x < ⊤)
    (hr : ∀ f : V → ℝ, Continuous f → (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
      WeakStar μ (fun j => kernelTest (Rj j) f) (kernelTest R f))
    (hp : ∀ f : V → ℝ, Continuous f → (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
      WeakStar μ (fun j => kernelTest (biasKernel (Rj j)) f) (kernelTest PiLim f))
    (hu : ∀ f : V → ℝ, Continuous f → (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
      ∀ ζ : X → ℝ, Integrable ζ μ → (∀ᵐ x ∂μ, 0 ≤ ζ x) →
        limsup (fun j => ∫ x, ζ x * (kernelTest (Rj j) f x *
          kernelTest (biasKernel (Rj j)) f x) ∂μ) atTop ≤
          ∫ x, ζ x * (kernelTest R f x * kernelTest PiLim f x) ∂μ) :
    (∀ᵐ x ∂μ, (0 < firstMoment R x ∧ firstMoment R x < ⊤) ∧
      ∀ A : Set V, MeasurableSet A →
        PiLim x A = (∫⁻ v in A, ENNReal.ofReal v.val ∂R x) / firstMoment R x) ∧
    TendstoInMeasure μ (fun j x => (firstMoment (Rj j) x).toReal) atTop
      (fun x => (firstMoment R x).toReal) := by
  have h : Input41 μ (fun j => kernelLaw (Rj j)) (fun j => kernelLaw (biasKernel (Rj j)))
      (kernelLaw R) (kernelLaw PiLim) := by
    refine ⟨fun _ => kernelLaw_measurable _,fun _ => kernelLaw_measurable _,
      kernelLaw_measurable _, kernelLaw_measurable _,?_,hr,hp,?_⟩
    · exact fun j => (hm j).mono (fun _ hx => biasKernel_exact hx)
    · exact fun f hf hb ζ hi hz => hu f hf hb ζ hi (Eventually.of_forall hz)
  obtain ⟨hs,ht,_⟩ := rigidity_4_1_bands h
  refine ⟨?_,ht⟩
  filter_upwards [hs] with x hx
  refine ⟨hx.1,?_⟩
  intro A hA
  rw [hx.kernel_eq]
  exact biasKernel_on hx.1 hA

end LSV.Young
