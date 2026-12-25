module

public import Lane_Product.NodeObservation

@[expose] public section

/-!
# §8 from segment subflows to the one-sided limit.

A single hypothesis `BlockCover` packages the data that must be
obtained from the fine segment laws. In particular it does not assume
the difference equation for the CDF, or any product/energy identities.
-/

noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal unitInterval
namespace LSV.ProductMeasure
open BernsteinGrid Forward Coarse

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] {z : Z → ℝ} {hz : UnitRow z}
  {V : ProbabilityMeasure (SkorokhodD01 × Z)} {N : ℕ}
  {time : ℝ → I} {A : Set ℝ} {Qh Fh Hh r p : Point → ℝ}
  {s t : ℝ}

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem segment_dynamics {ι : Type*} [Fintype ι] {B : Block ι N}
    {W : ι → ℝ → Node N → ℝ} (ht : Measurable time)
    (h : Subflow B W) (hs : B.s ≤ s) (hst : s ≤ t) (hb : t ≤ B.b)
    (hc : Presents B W Qh Fh Hh r p s t)
    (ho : ∀ b ∈ Icc s t, NodeObservation V hz (time b) N (total W b)) :
    Dynamics Qh Fh Hh r p (slide (labelCDF time V hz) (-((N:ℝ)⁻¹/2)))
      (slide (labelCDF time V hz) ((N:ℝ)⁻¹/2)) (N:ℝ)⁻¹ s t :=
  subflow_dynamics h hs hst hb hc (fun b h' y => (ho b h').cdf ht y)
    (slide_halves _ _)

/-- The finite label set is allowed to change from block to block.
Only nonempty intersections with the open coarse interval require data. -/
def BlockCover (time : ℝ → I) (V : ProbabilityMeasure (SkorokhodD01 × Z))
    (hz : UnitRow z) (N : ℕ) (Qh Fh Hh r p : Point → ℝ) (A : Set ℝ) : Prop :=
  ∃ (a : ℕ → ℝ) (m : ℕ), Monotone a ∧ A ⊆ Icc (a 0) (a m) ∧
    ∀ i < m, ∀ s t, Icc s t ⊆ A → s < t → a i ≤ s → t ≤ a (i+1) →
      ∃ (ι : Type) (_ : Fintype ι) (B : Block ι N) (W : ι → ℝ → Node N → ℝ),
        Subflow B W ∧ B.s ≤ s ∧ t ≤ B.b ∧ Presents B W Qh Fh Hh r p s t ∧
        ∀ b ∈ Icc s t, NodeObservation V hz (time b) N (total W b)

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem BlockCover.dynamics (h : BlockCover time V hz N Qh Fh Hh r p A)
    (ht : Measurable time) (hst : s ≤ t) (hA : Icc s t ⊆ A) :
    Dynamics Qh Fh Hh r p (slide (labelCDF time V hz) (-((N:ℝ)⁻¹/2)))
      (slide (labelCDF time V hz) ((N:ℝ)⁻¹/2)) (N:ℝ)⁻¹ s t := by
  obtain ⟨a,m,ha,hcov,hb⟩ := h
  apply Dynamics.cover (slide_halves _ _) a m ha (hcov (hA ⟨le_rfl,hst⟩)).1 hst
    (hcov (hA ⟨hst,le_rfl⟩)).2
  intro i hi x y hx hy hxy hx' hy'
  obtain ⟨ι,hι,B,W,hw,hs,ht',hc,ho⟩ :=
    hb i hi x y ((Icc_subset_Icc hx hy).trans hA) hxy hx' hy'
  exact segment_dynamics ht hw hs hxy.le ht' hc ho

variable {Λ q : Measure Point} {Q₀ : ProbabilityMeasure Z} {q₀ : I → ProbabilityMeasure ℝ}
  {μ : ℕ → ProbabilityMeasure (SkorokhodD01 × Z)}
  {ν : ProbabilityMeasure (SkorokhodD01 × Z)}
  {Q F H : Point → ℝ} {Qj Fj Hj rj pj : ℕ → Point → ℝ}
  {n : ℕ → ℕ}

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem balances_of_blocks (ht : Measurable time)
    (hf : GridFlux Λ Qj Fj Hj Q F H (fun i => (n i : ℝ)⁻¹))
    (hrj : ∀ i, UnitRow (rj i)) (hpj : ∀ i, UnitRow (pj i))
    (hb : ∀ᶠ i in atTop,
      BlockCover time (μ i) hz (n i) (Qj i) (Fj i) (Hj i) (rj i) (pj i) A) (J : Set ℝ) :
    LabelBalances time μ hz Qj Fj Hj rj pj (fun i => (n i : ℝ)⁻¹) A J := by
  intro v t a hv hA _ _
  filter_upwards [hb] with i hi
  have hu := labelCDF_unit ht (μ i) hz
  exact (hi.dynamics ht hv.le hA).balances hv.le (hf.pos i) (hu.slide _) (hu.slide _)
    (hrj i) (hpj i) (hf.flux.each i) (hf.drift.each i) (hf.energy i)

theorem testedLimits_of_blocks [IsFiniteMeasure Λ] {ι : Type*} {A J : ι → Set ℝ}
    (h : GridStop.ContinuousLimit q₀ Q₀ μ ν) (ht : Measurable time)
    {w : ι → Z → ℝ} (hw : ∀ l, UnitRow (w l))
    (hf : GridFlux Λ Qj Fj Hj Q F H (fun i => (n i : ℝ)⁻¹))
    (hrj : ∀ i, UnitRow (rj i)) (hpj : ∀ i, UnitRow (pj i))
    (ho : ∀ l, LabelOccupation time ν (hw l) q r (A l))
    (hb : ∀ l, ∀ᶠ i in atTop,
      BlockCover time (μ i) (hw l) (n i) (Qj i) (Fj i) (Hj i) (rj i) (pj i) (A l)) :
    TestedLimits Λ q Q F H A J (fun l => labelCDF time ν (hw l)) rj pj r :=
  testedLimits_of_paths h ht hw hf hrj hpj ho
    (fun l => balances_of_blocks ht hf hrj hpj (hb l) (J l))

end LSV.ProductMeasure
