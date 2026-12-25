module

public import Lane_Flux.WeakL2

@[expose] public section

/-!
# §5, equation fluxRoot, by the cell weak limit on [-1,2]

The same b is the genuine weak L² limit of all b_h and the Radon--Nikodym
density of the weighted reference occupation. This strengthens the
subsequence statement in the paper. Only the reference weak equation is assumed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace LSV.BernsteinGrid

variable {X : Type*} [TopologicalSpace X] [NormalSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {u : ℕ → X → ℝ} {K : ℝ}

omit [NormalSpace X] [IsFiniteMeasure ν] in
lemma dual_of_weak_grid
    (hseq : ∀ᶠ n in atTop, MemLp (u n) 2 μ ∧ (∫ x, u n x ^ 2 ∂μ) ≤ K)
    (ht : ∀ g : X →ᵇ ℝ, Tendsto (fun n ↦ ∫ x, u n x * g x ∂μ)
      atTop (𝓝 (∫ x, g x ∂ν))) : DualEnergy μ ν K := by
  intro g
  have hgsq : Integrable (fun x ↦ g x ^ 2) μ := by
    simp only [pow_two]
    exact (g*g).integrable (μ := μ)
  have hg := (memLp_two_iff_integrable_sq g.continuous.aestronglyMeasurable).mpr hgsq
  apply le_of_tendsto (((ht g).const_mul 2).sub_const _)
  filter_upwards [hseq] with n hn
  have hprod : Integrable (fun x ↦ u n x * g x) μ := hn.1.integrable_mul hg
  rw [← integral_const_mul, ← integral_sub (hprod.const_mul _) hgsq]
  refine (integral_mono ((hprod.const_mul _).sub hgsq) hn.1.integrable_sq ?_).trans hn.2
  intro x
  change 2 * (u n x * g x) - g x ^ 2 ≤ u n x ^ 2
  linarith only [sq_nonneg (u n x - g x)]

theorem weak_density_of_grid [μ.WeaklyRegular] [Measure.WeaklyRegular (μ + ν)]
    (hseq : ∀ᶠ n in atTop, MemLp (u n) 2 μ ∧ (∫ x, u n x ^ 2 ∂μ) ≤ K)
    (ht : ∀ g : X →ᵇ ℝ, Tendsto (fun n ↦ ∫ x, u n x * g x ∂μ)
      atTop (𝓝 (∫ x, g x ∂ν))) :
    weighted μ (rootDensity ν μ) = ν ∧ MemLp (rootDensity ν μ) 2 μ ∧
    (∫ x, rootDensity ν μ x ^ 2 ∂μ) ≤ K ∧
    ∀ f : X → ℝ, MemLp f 2 μ →
      Tendsto (fun n ↦ ∫ x, u n x * f x ∂μ) atTop
        (𝓝 (∫ x, rootDensity ν μ x * f x ∂μ)) := by
  have hd := dual_of_weak_grid hseq ht
  have he : weighted μ (rootDensity ν μ) = ν := rootDensity_eq hd.absolutelyContinuous
  obtain ⟨hb,hK⟩ := hd.square_integrable
  refine ⟨he,hb,hK,fun _ hf ↦ L2_weak_of_bcf hb hK hseq ?_ hf⟩
  intro g
  have h := ht g
  rw [← he, weighted_integral (rootDensity_meas _ _) (fun _ ↦ ENNReal.toReal_nonneg)] at h
  exact h

variable {T : ℝ} {q : ℝ → ProbabilityMeasure ℝ} {w : ST → ℝ}

abbrev cellRoot (π : Measure ST) (w : ST → ℝ) (T : ℝ) :=
  rootDensity (rootFlux π w) (spreadRect T)

theorem fluxRoot_cells {hq : Measurable q} (hT : 0 ≤ T)
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w (occ T q hq))
    (hfp : WeakFP T q (spatialL q w)) :
    let b := cellRoot (occ T q hq) w T
    weighted (spreadRect T) b = rootFlux (occ T q hq) w ∧
    MemLp b 2 (spreadRect T) ∧ (∫ x, b x ^ 2 ∂spreadRect T) ≤ energyCap T q w ∧
    ∀ f : ST → ℝ, MemLp f 2 (spreadRect T) →
      Tendsto (fun N ↦ ∫ x, rootGrid N q w x * f x ∂spreadRect T)
        atTop (𝓝 (∫ x, b x * f x ∂spreadRect T)) := by
  let _ := rootFlux_finite hw hi
  exact weak_density_of_grid
    ((eventually_ge_atTop (2:ℕ)).mono fun _ hN ↦ rootGrid_energy hT hs hm hw hi hfp hN)
    (rootGrid_weak hs hm hw hi)

end LSV.BernsteinGrid
