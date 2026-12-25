module

public import LSV.SegmentGlue

@[expose] public section

/-!
# §6. One-step append kernel for arbitrary segment laws

A label is the current node and previous-interval speed bin. The segment
law R i is the prescribed joint law of the *unscaled* terminal auxiliary
martingale and the segment path. A standard Borel path space suffices.
The standard Gaussian variable Z is the standardized base increment.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace LSV.Glue
open TerminalLaw
variable {ι Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {Q : Measure Ω} [IsProbabilityMeasure Q]
  [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
  {R : ι → ProbabilityMeasure (ℝ × S)} {L : Ω → ι} {Z : Ω → ℝ}

def terminal (R : ι → ProbabilityMeasure (ℝ × S)) (i : ι) : ProbabilityMeasure ℝ :=
  (R i).map Prod.fst

def draw (R : ι → ProbabilityMeasure (ℝ × S)) (i : ι) (z : ℝ) :=
  (terminal R i : Measure ℝ).quantile (rank z)

def mark (R : ι → ProbabilityMeasure (ℝ × S)) (L : Ω → ι) (Z : Ω → ℝ) (ω : Ω) :=
  draw R (L ω) (Z ω)

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
lemma draw_law (R : ι → ProbabilityMeasure (ℝ × S)) (i : ι) :
    MeasurePreserving (draw R i) (normal : Measure ℝ) (terminal R i : Measure ℝ) :=
  (Measure.measurePreserving_quantile _).comp rank_uniform

lemma measurable_row_apply {B : Type*} [MeasurableSpace B]
    (f : ι → ℝ → B) (hf : ∀ i, Measurable (f i)) (hL : Measurable L) (hZ : Measurable Z) :
    Measurable (fun ω ↦ f (L ω) (Z ω)) := by
  have hm : Measurable (Function.uncurry f) :=
    measurable_from_prod_countable_right (f := Function.uncurry f) hf
  exact hm.comp (hL.prodMk hZ)

lemma mark_meas (R : ι → ProbabilityMeasure (ℝ × S)) (hL : Measurable L)
    (hZ : Measurable Z) : Measurable (mark R L Z) := by
  exact measurable_row_apply (draw R) (fun i ↦ (draw_law R i).measurable) hL hZ

omit [IsProbabilityMeasure Q] in
omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
lemma mark_on (R : ι → ProbabilityMeasure (ℝ × S)) (hZ : Measurable Z)
    {A : Set Ω} (hA : MeasurableSet A) {i : ι} (hi : ∀ ω ∈ A, L ω = i)
    (hn : (Q.restrict A).map Z = Q A • (normal : Measure ℝ)) :
    (Q.restrict A).map (mark R L Z) = Q A • (terminal R i : Measure ℝ) := by
  have he : mark R L Z =ᵐ[Q.restrict A] (draw R i ∘ Z) := by
    filter_upwards [ae_restrict_mem hA] with ω hω
    simp only [mark, hi ω hω, Function.comp_apply]
  rw [Measure.map_congr he, ← Measure.map_map (draw_law R i).measurable hZ, hn,
    Measure.map_smul _ (draw_law R i).aemeasurable, (draw_law R i).map_eq]

variable [StandardBorelSpace S] [Nonempty S]

def rowKernel (R : ι → ProbabilityMeasure (ℝ × S)) (i : ι) : Kernel ℝ S :=
  condDistrib Prod.snd Prod.fst (R i : Measure (ℝ × S))

instance rowKernel_markov (R : ι → ProbabilityMeasure (ℝ × S)) (i : ι) :
    IsMarkovKernel (rowKernel R i) := by
  unfold rowKernel
  infer_instance

def append (R : ι → ProbabilityMeasure (ℝ × S)) (hL : Measurable L) (hZ : Measurable Z) :
    Kernel Ω S where
  toFun ω := rowKernel R (L ω) (mark R L Z ω)
  measurable' := by
    exact measurable_row_apply (fun i z ↦ rowKernel R i z) (fun i ↦ (rowKernel R i).measurable)
      hL (mark_meas R hL hZ)

instance append_markov (R : ι → ProbabilityMeasure (ℝ × S)) (hL : Measurable L)
    (hZ : Measurable Z) : IsMarkovKernel (append R hL hZ) where
  isProbabilityMeasure ω := by
    change IsProbabilityMeasure (rowKernel R (L ω) (mark R L Z ω))
    infer_instance

theorem appended_row (R : ι → ProbabilityMeasure (ℝ × S)) (hL : Measurable L)
    (hZ : Measurable Z) {A : Set Ω} (hA : MeasurableSet A) {i : ι}
    (hi : ∀ ω ∈ A, L ω = i)
    (hn : (Q.restrict A).map Z = Q A • (normal : Measure ℝ)) :
    ((Q ⊗ₘ append R hL hZ).restrict (Prod.fst ⁻¹' A)).map
      (fun z ↦ (mark R L Z z.1,z.2)) = Q A • (R i : Measure (ℝ × S)) := by
  have he : (Q.restrict A).map (mark R L Z) =
      Q A • (R i : Measure (ℝ × S)).map Prod.fst := mark_on R hZ hA hi hn
  have hκ (ω) (hω : ω ∈ A) : append R hL hZ ω = rowKernel R i (mark R L Z ω) := by
    change rowKernel R (L ω) _ = _
    rw [hi ω hω]
  have hb := segment_law (κ := append R hL hZ) hA (mark_meas R hL hZ)
    measurable_snd measurable_fst he hκ
  change _ = Q A • (R i : Measure (ℝ × S)).map id at hb
  rwa [Measure.map_id] at hb

end LSV.Glue
