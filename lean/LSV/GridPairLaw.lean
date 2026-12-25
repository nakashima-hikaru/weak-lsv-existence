module

public import LSV.GridNormalLaw
public import LSV.SegmentEstimate

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped NNReal unitInterval
namespace LSV.BernsteinGrid.Block
open Arrows
variable {ι : Type*} [Fintype ι] {N : ℕ} (B : Block ι N)
open Identification ProbabilityTheory TauCeti TauCeti.Probability

/-- Terminal increment, in physical rather than standardized units,
stored alongside the full private segment driver. -/
def pair (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) (x : Segment N) :=
  (B.Khat i k₀ hκ 1 x,x)

theorem pair_meas (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) :
    Measurable (B.pair i k₀ hκ) :=
  (((B.Khat_mart i k₀ hκ).1 1).measurable.mono ((B.auxF i k₀ hκ).le 1) le_rfl).prodMk
    measurable_id'

def rows {κ : ℝ} (hκ : 0 < κ) (r : Node N × ι) :
    ProbabilityMeasure (ℝ × Segment N) :=
  ⟨(B.auxLaw r.2).map (B.pair r.2 r.1 hκ),inferInstance⟩

theorem pair_law (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) :
    MeasurePreserving (B.pair i k₀ hκ) (B.auxLaw i)
      (B.rows hκ (k₀,i) : Measure (ℝ × Segment N)) :=
  ⟨B.pair_meas _ _ _,rfl⟩

theorem cloud_law (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) :
    MeasurePreserving (fun a : ℝ × Segment N ↦ a.2.1)
      (B.rows hκ (k₀,i) : Measure (ℝ × Segment N)) (B.law i) := by
  refine ⟨measurable_snd.fst, ?_⟩
  rw [← (B.pair_law i k₀ hκ).map_eq,Measure.map_map measurable_snd.fst
    (B.pair_meas i k₀ hκ)]
  exact measurePreserving_fst.map_eq

theorem rows_standardized (hl : B.s < B.b) (r : Node N × ι) {κ : ℝ} (hκ : 0 < κ) :
    MeasurePreserving (fun z ↦ z / √(B.b - B.s))
      (Glue.terminal (B.rows hκ) r : Measure ℝ)
      ((B.standardized_row hl r.2 r.1 hκ).law : Measure ℝ) := by
  have hm : Measurable (fun z : ℝ ↦ z / √(B.b - B.s)) := measurable_id'.div_const _
  refine ⟨hm, ?_⟩
  rw [Glue.terminal,ProbabilityMeasure.toMeasure_map,Measure.map_map hm measurable_fst,
    ← (B.pair_law r.2 r.1 hκ).map_eq,Measure.map_map (hm.comp measurable_fst)
      (B.pair_meas r.2 r.1 hκ)]
  rfl

end LSV.BernsteinGrid.Block
