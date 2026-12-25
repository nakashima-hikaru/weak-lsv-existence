/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
The auxiliary rigidity argument. Use distance to a finite net of the compactified state
space to pass from scalar second moments to convergence in measure.
-/
module

public import Lane_Rigidity.StableTests
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Young
variable {X T : Type*} [MeasurableSpace X] [MetricSpace T] [MeasurableSpace T]
  [BorelSpace T] [CompactSpace T] [SecondCountableTopology T]
  {μ : Measure X} [IsFiniteMeasure μ] {Z : ℕ → X → T} {K : Kernel X T} [IsMarkovKernel K]

omit [IsMarkovKernel K] in
theorem Stable.metric (h : Stable μ Z K) (hZ : ∀ n, Measurable (Z n))
    {z : X → T} (hz : Measurable z) (he : ∀ᵐ x ∂μ, K x = Measure.dirac (z x)) :
    TendstoInMeasure μ Z atTop z := by
  classical
  apply tendstoInMeasure_iff_measureReal_dist.mpr
  intro ε hε
  obtain ⟨s,_,hs,hcover⟩ := finite_cover_balls_of_compact (X := T) isCompact_univ
    (by positivity : 0 < ε/4)
  let t := hs.toFinset
  let c := (ε/2)^2
  have hc : 0 < c := by unfold c; positivity
  let E := fun n => {x | ε ≤ dist (Z n x) (z x)}
  have hE (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_le measurable_const ((hZ n).dist hz)
  let U := fun n y x => (dist (Z n x) y - dist (z x) y)^2
  have hi (n : ℕ) (y : T) : Integrable (U n y) μ :=
    continuous_comp_int μ (F := fun p : T × T => (dist p.1 y-dist p.2 y)^2)
      (by fun_prop) ((hZ n).prodMk hz)
  have hnet (n : ℕ) (x : X) :
      (E n).indicator (fun _ => c) x ≤ ∑ y ∈ t, U n y x := by
    by_cases hx : x ∈ E n
    · rw [indicator_of_mem hx]
      obtain ⟨y,hy,hball⟩ := mem_iUnion₂.mp (hcover (mem_univ (z x)))
      have hy' : y ∈ t := hs.mem_toFinset.mpr hy
      apply le_trans _ (Finset.single_le_sum (f := fun y => U n y x)
        (fun _ _ => sq_nonneg _) hy')
      change ε ≤ dist (Z n x) (z x) at hx
      have hd := mem_ball.mp hball
      have ht := dist_triangle (Z n x) y (z x)
      rw [dist_comm y (z x)] at ht
      exact pow_le_pow_left₀ (half_pos hε).le (by linarith :
        ε/2 ≤ dist (Z n x) y - dist (z x) y) 2
    · rw [indicator_of_notMem hx]
      exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hbound (n : ℕ) : μ.real (E n) ≤ (∑ y ∈ t, ∫ x, U n y x ∂μ) / c := by
    have hi' := integral_mono ((integrable_const c).indicator (hE n))
      (integrable_finsetSum t (fun y _ => hi n y)) (hnet n)
    rw [integral_indicator_const _ (hE n),smul_eq_mul,integral_finsetSum t
      (fun y _ => hi n y)] at hi'
    exact (le_div_iff₀ hc).mpr hi'
  have hsum : Tendsto (fun n => ∑ y ∈ t, ∫ x, U n y x ∂μ) atTop (𝓝 (∑ _ ∈ t, (0:ℝ))) := by
    apply tendsto_finsetSum
    intro y _
    exact h.square hZ hz he (F := fun z => dist z y) (continuous_id.dist continuous_const)
  rw [Finset.sum_const_zero] at hsum
  have hdiv := hsum.div_const c
  rw [zero_div] at hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
    (fun _ => measureReal_nonneg) hbound

/-- Applying the preceding argument after every extraction eliminates
the subsequences without introducing pointwise hypotheses. -/
theorem metric_of_every_extraction (hZ : ∀ n, Measurable (Z n))
    {z : X → T} (hz : Measurable z)
    (h : ∀ s : ℕ → ℕ, StrictMono s →
      ∃ (t : ℕ → ℕ) (K : Kernel X T), StrictMono t ∧ IsMarkovKernel K ∧
        Stable μ (Z ∘ s ∘ t) K ∧ (∀ᵐ x ∂μ, K x = Measure.dirac (z x))) :
    TendstoInMeasure μ Z atTop z := by
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (hZ n).aestronglyMeasurable)).mpr
  intro s hs
  obtain ⟨t,K,ht,hK,hstable,hdirac⟩ := h s hs
  have : IsMarkovKernel K := hK
  obtain ⟨r,hr,ha⟩ :=
    (hstable.metric (fun n => hZ (s (t n))) hz hdirac).exists_seq_tendsto_ae
  exact ⟨t ∘ r,ht.comp hr,ha⟩

end LSV.Young
