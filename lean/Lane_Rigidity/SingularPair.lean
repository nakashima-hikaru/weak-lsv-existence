/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
The auxiliary rigidity argument: complete the singular pairing argument. Only the two
coordinate marginals are dominated. Neither S nor L must have a density
relative to κ ⊗ κ, and the likelihood ratio a need only be measurable.
-/
module

public import Lane_Rigidity.Cells
public import Lane_Rigidity.Quantization

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Matrix
open scoped Topology

namespace LSV.Rigidity
variable {α : Type*} [MeasurableSpace α]

def SymmetricCells (S : Measure (α × α)) : Prop :=
  ∀ s t : Set α, MeasurableSet s → MeasurableSet t →
    S (s ×ˢ t) = S (t ×ˢ s)

/-- A random point drawn from κ almost surely lands in a positive-mass
cell in every partition of the sequence. -/
theorem live_cells (κ : Measure α) [IsFiniteMeasure κ] {k : ℕ → ℕ}
    (c : ∀ n, α → Fin (k n)) :
    ∀ᵐ x ∂κ, ∀ n, 0 < κ.real (fibre (c n) (c n x)) := by
  refine ae_all_iff.mpr (fun n => ?_)
  have haux : ∀ᵐ x ∂κ, ∀ i : Fin (k n), c n x = i → 0 < κ.real (fibre (c n) i) := by
    refine ae_all_iff.mpr (fun i => ?_)
    by_cases h : κ.real (fibre (c n) i) = 0
    · have hz := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx
      exact fun he => (hx he).elim
    · exact Eventually.of_forall fun _ _ => lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
  exact haux.mono fun x hx => hx _ rfl

theorem kernel_measurable {v a : α → ℝ} (hv : Measurable v) (ha : Measurable a) :
    Measurable (kernel v a) := by unfold kernel K; fun_prop

omit [MeasurableSpace α] in
theorem kernel_bound {v a : α → ℝ} (hv : ∀ x, 0 < v x)
    (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (p : α × α) :
    0 ≤ kernel v a p ∧ kernel v a p ≤ 1 :=
  K_mem (hv _) (hv _) (ha _) (ha _)

theorem avgCell_tendsto (κ : Measure α) [IsFiniteMeasure κ] (S : Measure (α × α))
    (h₁ : S.fst ≪ κ) (h₂ : S.snd ≪ κ)
    {v a : α → ℝ} (hv : ∀ x, 0 < v x) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1)
    (hi : Integrable (kernel v a) (κ.prod κ))
    (hc : ∀ n, Measurable (classify v a n)) :
    ∀ᵐ p ∂S, Tendsto (fun n => avgCell κ (kernel v a) (classify v a n)
      (classify v a n p.1) (classify v a n p.2)) atTop (𝓝 (kernel v a p)) := by
  have h := live_cells κ (classify v a)
  have hfst := ae_of_ae_map (μ := S) measurable_fst.aemeasurable (h.filter_mono h₁.ae_le)
  have hsnd := ae_of_ae_map (μ := S) measurable_snd.aemeasurable (h.filter_mono h₂.ae_le)
  filter_upwards [hfst,hsnd] with p hp₁ hp₂
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [kernel_oscillation hv ha p (half_pos hε)] with n hn
  have hh := avgCell_interval κ hi (hc n) (hp₁ n) (hp₂ n)
    (l := kernel v a p - ε/2) (u := kernel v a p + ε/2)
    (fun q hq => by
      have he := hn q hq.1 hq.2
      rw [Real.dist_eq, abs_lt] at he
      constructor <;> linarith)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

section Cells
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

omit [Fintype ι] in
theorem cellDefect_symm {S L : Measure (α × α)}
    (hS : SymmetricCells S) (hL : SymmetricCells L) {c : α → ι} (hc : Measurable c) :
    (cellDefect S L c).IsHermitian := by
  have hp : Measurable (pairLabel c) :=
    (hc.comp measurable_fst).prodMk (hc.comp measurable_snd)
  have he (μ : Measure (α × α)) (i j : ι) :
      (μ.map (pairLabel c)).real {(i,j)} = μ.real (fibre c i ×ˢ fibre c j) := by
    have hh : pairLabel c ⁻¹' {(i,j)} = fibre c i ×ˢ fibre c j := by
      ext p; simp [pairLabel,fibre]
    rw [Measure.real, Measure.map_apply hp (measurableSet_singleton _), hh]
    rfl
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [cellDefect,Matrix.of_apply,star_trivial,he]
  simp only [Measure.real]
  rw [hS _ _ (fibre_measurable hc j) (fibre_measurable hc i),
      hL _ _ (fibre_measurable hc j) (fibre_measurable hc i)]

theorem cell_test {c : α → ι} (hc : Measurable c) (z : ι → ℝ) :
    Measurable (fun y => z (c y)) ∧ ∃ B, ∀ y, |z (c y)| ≤ B := by
  refine ⟨(measurable_of_finite z).comp hc, ∑ i, |z i|, fun y => ?_⟩
  exact Finset.single_le_sum (f := fun i => |z i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (c y))
end Cells

/-- A singular positive semidefinite defect pairs nonnegatively with Kₐ.
The proof does not substitute point samples for cell averages. -/
theorem singular_pairing (κ : Measure α) [IsFiniteMeasure κ]
    (S L : Measure (α × α)) [IsFiniteMeasure S] [IsFiniteMeasure L]
    (hS : SymmetricCells S) (hL : SymmetricCells L)
    (h₁ : S.fst ≪ κ) (h₂ : S.snd ≪ κ) (h₃ : L.fst ≪ κ) (h₄ : L.snd ≪ κ)
    {v a : α → ℝ} (hv : ∀ x, 0 < v x) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1)
    (hmv : Measurable v) (hma : Measurable a)
    (hg : ∀ φ : α → ℝ, Measurable φ → (∃ B, ∀ x, |φ x| ≤ B) →
      (∫ p, φ p.1 * φ p.2 ∂L) ≤ (∫ p, φ p.1 * φ p.2 ∂S))
    (hk : ∀ φ : α → ℝ, Measurable φ → (∃ B, ∀ x, |φ x| ≤ B) →
      0 ≤ ∫ p, kernel v a p * (φ p.1 * φ p.2) ∂κ.prod κ) :
    (∫ p, kernel v a p ∂L) ≤ ∫ p, kernel v a p ∂S := by
  have hm := kernel_measurable hmv hma
  have hb := kernel_bound hv ha
  have hi : Integrable (kernel v a) (κ.prod κ) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    exact Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb p).1]
      exact (hb p).2
  have hs (p : α × α) : kernel v a p.swap = kernel v a p :=
    K_swap (v p.1) (v p.2) (a p.1) (a p.2)
  have hc := classify_measurable hmv hma
  refine partition_limit S L (classify v a) hc
    (fun n => avgCell κ (kernel v a) (classify v a n)) ?_ ?_
    (fun n => avgCell_bound κ hi hb (hc n)) _
    (avgCell_tendsto κ S h₁ h₂ hv ha hi hc)
    (avgCell_tendsto κ L h₃ h₄ hv ha hi hc)
  · intro n
    apply avgCell_psd κ hm (fun p => (hb p).1) hs hi (hc n)
    intro z
    obtain ⟨h₅,h₆⟩ := cell_test (hc n) z
    exact hk _ h₅ h₆
  · intro n
    apply psd_cellDefect S L (hc n) (cellDefect_symm hS hL (hc n))
    intro z
    obtain ⟨h₅,h₆⟩ := cell_test (hc n) z
    exact hg _ h₅ h₆

end LSV.Rigidity
