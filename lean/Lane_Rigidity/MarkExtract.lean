/-
Section 8. Stable compactness by a single application of Prokhorov
to the joint probability after normalization, followed by disintegration.
All bounded continuous tests share the same subsequence and limit row.
-/
module

public import Lane_Rigidity.MarkTight

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology unitInterval

namespace LSV.GridKernel
open Young BernsteinGrid RigidityGrid RateControl RateApprox GridStop ProductMeasure

open scoped BoundedContinuousFunction
local instance extractPolish : PolishSpace V := isOpen_Ioi.polishSpace
local instance extractNonempty : Nonempty V := ⟨positive 1⟩

variable {μ : Measure ST} {K : ℕ → Kernel ST V} [∀ j, IsMarkovKernel (K j)]

def JointMark (μ : Measure ST) [IsProbabilityMeasure μ] (L : Kernel ST V)
    [IsMarkovKernel L] : ProbabilityMeasure (ST × V) :=
  ⟨μ ⊗ₘ L,inferInstance⟩

theorem MarkTight.limit [IsProbabilityMeasure μ] (h : MarkTight μ K) :
    ∃ (ν : ProbabilityMeasure (ST × V)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => JointMark μ (K (φ n))) atTop (𝓝 ν) ∧
      (ν : Measure (ST × V)).fst = μ := by
  let G := fun j => JointMark μ (K j)
  let A := range G
  have ht : IsTightMeasureSet {((p : ProbabilityMeasure (ST × V)) : Measure (ST × V)) |
      p ∈ A} := by
    apply IsTightMeasureSet.prodMk
    · apply (isTightMeasureSet_singleton (μ := μ)).subset
      rintro _ ⟨_,⟨_,⟨j,rfl⟩,rfl⟩,rfl⟩
      exact Measure.fst_compProd _ _
    · apply h.snd.subset
      rintro _ ⟨_,⟨_,⟨j,rfl⟩,rfl⟩,rfl⟩
      exact ⟨j,rfl⟩
  have hcomp := isCompact_closure_of_isTightMeasureSet (S := A) ht
  obtain ⟨ν,_,s,hs,hlim⟩ := hcomp.tendsto_subseq
    (x := G) (fun n => subset_closure (mem_range_self n))
  refine ⟨ν,s,hs,hlim,?_⟩
  have hfst := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_fst
  let u : ProbabilityMeasure ST := ⟨μ,inferInstance⟩
  have hconst : Tendsto (fun n => (G (s n)).map Prod.fst) atTop (𝓝 u) := by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n => Subtype.ext (Measure.fst_compProd μ (K (s n))).symm
  have he : ν.map Prod.fst = u := tendsto_nhds_unique hfst hconst
  exact congrArg (fun p : ProbabilityMeasure ST => p.toMeasure) he

theorem MarkTight.stable [IsProbabilityMeasure μ] {ν : ProbabilityMeasure (ST × V)}
    {φ : ℕ → ℕ} (hl : Tendsto (fun j => JointMark μ (K (φ j))) atTop (𝓝 ν))
    (he : (ν : Measure (ST × V)).fst = μ)
    {f : V → ℝ} (hc : Continuous f) (hf : UnitRow f) :
    WeakStar μ (fun j => kernelTest (K (φ j)) f)
      (kernelTest (ν : Measure (ST × V)).condKernel f) := by
  let L := (ν : Measure (ST × V)).condKernel
  have hd : μ ⊗ₘ L = (ν : Measure (ST × V)) := by
    rw [← he]
    exact Measure.disintegrate _ _
  let F := BoundedContinuousFunction.mkOfBound (⟨f,hc⟩ : C(V,ℝ)) 1
    (fun x y => (Real.dist_eq _ _).trans_le (abs_sub_le_window (hf.bound x) (hf.bound y)))
  intro g hg
  let u := kernelTest L f
  let r := fun j => kernelTest (K (φ j)) f
  have h₁ : UnitRow u := test_unit L hf
  have h₂ (j) : UnitRow (r j) := test_unit _ hf
  have hw (v : ST →ᵇ ℝ) : Tendsto (fun j => ∫ x, v (id x) * r j x ∂μ) atTop
      (𝓝 (∫ y, v y * u y ∂μ.map id)) := by
    let w : ST × V →ᵇ ℝ :=
      (v.compContinuous ⟨Prod.fst,continuous_fst⟩) * (F.compContinuous ⟨Prod.snd,continuous_snd⟩)
    have hinter (M : Kernel ST V) [IsMarkovKernel M] :
        (∫ z, w z ∂μ ⊗ₘ M) = ∫ x, v x * kernelTest M f x ∂μ := by
      have hi : Integrable w (μ ⊗ₘ M) :=
        Integrable.of_bound w.continuous.measurable.aestronglyMeasurable ‖w‖
          (Eventually.of_forall w.norm_coe_le_norm)
      rw [Measure.integral_compProd hi]
      exact integral_congr_ae (Eventually.of_forall fun x => integral_const_mul (v x) f)
    have him := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl) w
    have eqn (j : ℕ) : (∫ z, w z ∂(JointMark μ (K (φ j)) : Measure (ST × V))) =
        ∫ x, v x * r j x ∂μ := hinter _
    have eqv : (∫ z, w z ∂(ν : Measure (ST × V))) = ∫ x, v x * u x ∂μ := by
      rw [← hd]; exact hinter L
    simp_rw [eqn,eqv] at him
    rw [Measure.map_id]
    exact him
  have hg' : Integrable g (μ.map id) := by rwa [Measure.map_id]
  have hh := across_dense (μ := μ) measurable_id r u zero_le_one
    (fun j => (h₂ j).measurable) h₁.measurable (fun j => (h₂ j).norm_le) h₁.norm_le hw g hg'
  rw [Measure.map_id] at hh
  exact hh

theorem MarkTight.extract [IsFiniteMeasure μ] (h : MarkTight μ K) :
    ∃ (φ : ℕ → ℕ) (L : Kernel ST V), StrictMono φ ∧ IsMarkovKernel L ∧
      ∀ f : V → ℝ, Continuous f → (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
        WeakStar μ (fun j => kernelTest (K (φ j)) f) (kernelTest L f) := by
  by_cases h0 : μ univ = 0
  · refine ⟨id,Kernel.const ST (Measure.dirac (positive 1)),strictMono_id,inferInstance,?_⟩
    intro f _ _ g _
    simp [Measure.measure_univ_eq_zero.mp h0]
  let a := μ univ
  have ht : a ≠ ∞ := measure_ne_top _ _
  let lam₀ := a⁻¹ • μ
  have : IsProbabilityMeasure lam₀ := by
    rw [isProbabilityMeasure_iff]
    exact ENNReal.inv_mul_cancel h0 ht
  have ht' : MarkTight lam₀ K := h.scale
    (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr ht) (ENNReal.inv_ne_top.mpr h0))
  obtain ⟨ν,s,hs,hlim,he⟩ := ht'.limit
  refine ⟨s,(ν : Measure (ST × V)).condKernel,hs,inferInstance,?_⟩
  intro f hc hb g hg
  have hg' : Integrable g lam₀ := hg.smul_measure (ENNReal.inv_ne_top.mpr h0)
  have he' : a • lam₀ = μ := by
    unfold lam₀
    rw [smul_smul,ENNReal.mul_inv_cancel h0 ht,one_smul]
  have hu := (MarkTight.stable hlim he hc ⟨hc.measurable,hb⟩ g hg').const_smul a.toReal
  rw [← he']
  simp_rw [integral_smul_measure]
  exact hu

end LSV.GridKernel
