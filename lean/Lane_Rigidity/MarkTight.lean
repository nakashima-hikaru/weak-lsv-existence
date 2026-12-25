/-
Section 8. Tightness for a sequence of actual row kernels on (0,∞).
The finite base is allowed to vanish. The hypothesis is only an
eventual estimate on the integrated bounded tail tests.
-/
module

public import Lane_Rigidity.ProjectedRows

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology unitInterval

namespace LSV.GridKernel
open Young BernsteinGrid RigidityGrid RateControl RateApprox GridStop ProductMeasure

local instance tightPolish : PolishSpace V := isOpen_Ioi.polishSpace

def MarkTight (μ : Measure ST) (K : ℕ → Kernel ST V) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : Set V, IsCompact C ∧ ∃ f : V → ℝ,
    UnitRow f ∧ (∀ v, v ∉ C → f v = 1) ∧
    ∀ᶠ j in atTop, (∫ x, kernelTest (K j) f x ∂μ) ≤ ε

variable {μ : Measure ST} [IsFiniteMeasure μ] {K : ℕ → Kernel ST V}
  [∀ j, IsMarkovKernel (K j)]

omit [IsFiniteMeasure μ] [∀ (j : ℕ), IsMarkovKernel (K j)] in
theorem MarkTight.scale (h : MarkTight μ K) {c : ℝ≥0∞} (hc : 0 < c.toReal) :
    MarkTight (c • μ) K := by
  intro ε he
  obtain ⟨C,hC,f,hf,hu,hl⟩ := h (ε/c.toReal) (div_pos he hc)
  refine ⟨C,hC,f,hf,hu,?_⟩
  filter_upwards [hl] with j hj
  rw [integral_smul_measure,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hj hc.le).trans_eq (mul_div_cancel₀ ε hc.ne')

theorem integrated_mark_bound {L : Kernel ST V} [IsMarkovKernel L]
    {C : Set V} (hC : IsCompact C) {f : V → ℝ} (hf : UnitRow f)
    (hu : ∀ v, v ∉ C → f v = 1) :
    (μ ⊗ₘ L).snd.real Cᶜ ≤ ∫ x, kernelTest L f x ∂μ := by
  have hm := hC.isClosed.measurableSet.compl
  rw [← integral_indicator_one hm]
  have hi : Integrable (fun z : ST × V => f z.2) (μ ⊗ₘ L) :=
    (hf.comp measurable_snd).integrable
  have eqn : (∫ v, f v ∂(μ ⊗ₘ L).snd) = ∫ x, kernelTest L f x ∂μ := by
    rw [Measure.snd,integral_map measurable_snd.aemeasurable
      hf.measurable.aestronglyMeasurable,Measure.integral_compProd hi]
    rfl
  rw [← eqn]
  refine integral_mono ((integrable_const (1:ℝ)).indicator hm) hf.integrable ?_
  intro v
  by_cases hv : v ∈ C
  · rw [indicator_of_notMem (show v ∉ Cᶜ from fun h => h hv)]
    exact (hf.bound v).1
  · rw [indicator_of_mem (show v ∈ Cᶜ from hv),hu v hv]
    exact le_rfl

theorem mark_tail_extend (ν : ℕ → Measure V) [∀ j, IsFiniteMeasure (ν j)]
    (ε : ℝ≥0∞) (he : 0 < ε) {C : Set V} (hC : IsCompact C)
    (h : ∀ᶠ j in atTop, ν j Cᶜ ≤ ε) :
    ∃ D : Set V, IsCompact D ∧ ∀ j, ν j Dᶜ ≤ ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have aux (n : ℕ) : ∃ D : Set V, IsCompact D ∧ C ⊆ D ∧ ∀ j < n, ν j Dᶜ ≤ ε := by
    induction n with
    | zero => exact ⟨C,hC,Subset.rfl,fun j hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ n ih =>
      obtain ⟨D,hD,hCD,hD'⟩ := ih
      obtain ⟨F,hF,hF'⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (isTightMeasureSet_singleton (μ := ν n)) ε he
      refine ⟨D ∪ F,hD.union hF,hCD.trans subset_union_left,fun j hj => ?_⟩
      rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|hj
      · exact (measure_mono (compl_subset_compl.mpr subset_union_right)).trans
          (hF' _ (mem_singleton _))
      · exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans (hD' _ hj)
  obtain ⟨D,hD,hCD,hD'⟩ := aux N
  refine ⟨D,hD,fun j => ?_⟩
  rcases lt_or_ge j N with hj|hj
  · exact hD' _ hj
  · exact (measure_mono (compl_subset_compl.mpr hCD)).trans (hN _ hj)

theorem MarkTight.snd (h : MarkTight μ K) :
    IsTightMeasureSet (range fun j => (μ ⊗ₘ K j).snd) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε he
  by_cases htop : ε = ⊤
  · exact ⟨∅,isCompact_empty,fun _ _ => htop ▸ le_top⟩
  obtain ⟨C,hC,f,hf,hu,hl⟩ := h ε.toReal (ENNReal.toReal_pos he.ne' htop)
  have h' : ∀ᶠ j in atTop, (μ ⊗ₘ K j).snd Cᶜ ≤ ε := by
    filter_upwards [hl] with j hj
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) htop).mp
      ((integrated_mark_bound hC hf hu).trans hj)
  obtain ⟨D,hD,hD'⟩ := mark_tail_extend (fun j => (μ ⊗ₘ K j).snd) ε he hC h'
  refine ⟨D,hD,?_⟩
  rintro _ ⟨j,rfl⟩
  exact hD' j

end LSV.GridKernel
