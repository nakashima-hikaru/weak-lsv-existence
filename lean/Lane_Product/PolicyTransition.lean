module

public import Lane_Identification.GridTape
public import Lane_RateUI.BranchMass
public import LSV.GridTransition

@[expose] public section

/-!
# §8. Conditional transition of the true Gaussian/Poisson tape.
The conditioning is with respect to the final tape law and the
declared past. Only the cloud marginal is used.
-/
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal unitInterval
namespace LSV.ProductMeasure.Spread
open BernsteinGrid BernsteinGrid.Block Glue RateControl

variable {Z E H ι : Type*} [MeasurableSpace Z] [MeasurableSpace E] [MeasurableSpace H]
  [MeasurableSpace ι] [Fintype ι] [MeasurableSingletonClass ι] {N : ℕ}
  (p : Policy Z E H (Segment N) (Node N × ι))
  {j : ℕ} {B : Block ι N} {κ : ℝ} {hκ : 0 < κ}

theorem segment_transition (hj : j < p.schedule.steps) (hr : p.family j = B.rows hκ)
    {u : Space Z H (Segment N) → Node N} {t : ℝ}
    (hu : ∀ᵐ w ∂p.full, u w = atNode (p.row j w).1 (w.2.2 j).1 t)
    (k : Node N) :
    p.full[fun w => if u w = k then (1:ℝ) else 0 | p.past j] =ᵐ[p.full]
      (fun w => B.K (p.row j w).2 (p.row j w).1 t k) := by
  let ψ := fun (a : Node N × ι) (w : ℝ × Segment N) => atom k (atNode a.1 w.2.1 t)
  have hm (a) : Measurable (ψ a) :=
    (atom_event _ _ _).comp measurable_snd.fst
  have hi (a) : Integrable (ψ a) (p.family j a : Measure (ℝ × Segment N)) := by
    rw [hr]
    exact ((B.cloud_law a.2 a.1 hκ).integrable_comp
      (atom_event a.1 t k).aestronglyMeasurable).mpr (B.atom_int _ _ _ _)
  have he (a) : (∫ w, ψ a w ∂(p.family j a : Measure (ℝ × Segment N))) =
      B.K a.2 a.1 t k := by
    rw [hr,K,← (B.cloud_law a.2 a.1 hκ).map_eq,
      integral_map measurable_snd.fst.aemeasurable (atom_event a.1 t k).aestronglyMeasurable]
  have ha := (Identification.segment_by_row p hj ψ hm hi).2
  refine (condExp_congr_ae ?_).trans (ha.trans (Eventually.of_forall fun w => he _))
  filter_upwards [hu] with w hw
  simp only [ψ,hw,atom_eq]

end LSV.ProductMeasure.Spread
