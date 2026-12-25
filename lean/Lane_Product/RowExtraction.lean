module

public import Lane_Product.CenteredLimit
public import Lane_Rigidity.StableTests
public import Lane_Rigidity.StableExtract

@[expose] public section

/-!
# §8. Extract the two weak-star limits simultaneously.

Use Young compactness for the graph into [0,1]²; its coordinates
yield p and χ.  This gives the required sequential extraction on
the Euclidean base directly and includes the zero flux case.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace LSV.ProductMeasure

abbrev RowPair := (Icc (0 : ℝ) 1) × (Icc (0 : ℝ) 1)

variable {α : Type*} [MeasurableSpace α] {Λ : Measure α} [IsFiniteMeasure Λ]

theorem row_mean_unit (K : Kernel α RowPair) [IsMarkovKernel K]
    {f : RowPair → ℝ} (hc : Continuous f) (hf : ∀ y, f y ∈ Icc (0:ℝ) 1) :
    UnitRow (fun x => ∫ y, f y ∂K x) := by
  refine ⟨(hc.measurable.stronglyMeasurable.integral_kernel (κ := K)).measurable, ?_⟩
  intro x
  refine ⟨integral_nonneg (fun y => (hf y).1), ?_⟩
  have h := integral_mono (Young.continuous_int (K x) hc) (integrable_const (1:ℝ))
    (fun y => (hf y).2)
  simpa using h

variable [StandardBorelSpace α] {rj pj : ℕ → α → ℝ} {r : α → ℝ}

theorem extract_pair (Λ : Measure α) [IsFiniteMeasure Λ]
    (hr : ∀ j, UnitRow (rj j)) (hp : ∀ j, UnitRow (pj j)) :
    ∃ (v : ℕ → ℕ) (p χ : α → ℝ), StrictMono v ∧ UnitRow p ∧ UnitRow χ ∧
      RowWeakStar Λ (fun j => pj (v j)) p ∧
      RowWeakStar Λ (fun j x => rj (v j) x * pj (v j) x) χ := by
  let Z : ℕ → α → RowPair := fun j x =>
    (⟨pj j x,(hp j).bound x⟩,⟨rj j x * pj j x,((hr j).mul (hp j)).bound x⟩)
  have hm : ∀ j, Measurable (Z j) := fun j =>
    ((hp j).measurable.subtype_mk).prodMk
      (((hr j).mul (hp j)).measurable.subtype_mk)
  obtain ⟨v,K,hv,hK,hstable⟩ := Young.extract Λ Z hm
  let f : RowPair → ℝ := fun p => p.1.1
  let g : RowPair → ℝ := fun p => p.2.1
  have hf : Continuous f := continuous_subtype_val.comp continuous_fst
  have hg : Continuous g := continuous_subtype_val.comp continuous_snd
  refine ⟨v,_,_,hv,row_mean_unit K hf (fun y => y.1.2),
    row_mean_unit K hg (fun y => y.2.2),hstable.test hf,hstable.test hg⟩

/-- What is left after the extraction: an inequality for each actual pair
of weak-star limits on a single strictly increasing subsequence. -/
theorem pairedLimits_of_bounds (hr : ∀ j, UnitRow (rj j)) (hp : ∀ j, UnitRow (pj j))
    (hcmp : ∀ (s : ℕ → ℕ) (p χ : α → ℝ), StrictMono s → UnitRow p → UnitRow χ →
      RowWeakStar Λ (fun j => pj (s j)) p →
      RowWeakStar Λ (fun j x => rj (s j) x * pj (s j) x) χ →
      (∀ᵐ x ∂Λ, χ x ≤ r x * p x)) :
    PairedLimits Λ rj pj r := by
  intro u hu
  obtain ⟨v,p,χ,hv,hp',hc',h₁,h₂⟩ := extract_pair Λ
    (rj := rj ∘ u) (pj := pj ∘ u) (fun j => hr (u j)) (fun j => hp (u j))
  exact ⟨v,p,χ,hv,hp',hc',h₁,h₂,hcmp (u ∘ v) p χ (hu.comp hv) hp' hc' h₁ h₂⟩

end LSV.ProductMeasure
