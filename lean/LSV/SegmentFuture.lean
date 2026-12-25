module

public import LSV.SegmentGlue
public import Mathlib.Probability.Independence.Basic

@[expose] public section

/-!
# §6. No future base information is revealed by appending a segment

X encodes the available past, including the base up to the right end
of this segment. A subsequent base increment Z is independent of X.
If a kernel factors through X, the extended past (X,segment) is still
independent of Z. The proof works with finite measures on past events.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace LSV.Glue
variable {Ω S E F : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  [MeasurableSpace E] [MeasurableSpace F]
  {Q : Measure Ω} [IsProbabilityMeasure Q] {κ : Kernel Ω S} [IsMarkovKernel κ]
  {X : Ω → E} {Z : Ω → F}

omit [IsProbabilityMeasure Q] in
lemma restricted_law (hX : Measurable X) (h : IndepFun X Z Q)
    {B : Set F} (hB : MeasurableSet B) :
    (Q.restrict (Z ⁻¹' B)).map X = Q (Z ⁻¹' B) • Q.map X := by
  ext A hA
  rw [Measure.map_apply hX hA, Measure.restrict_apply (hX hA),
    h.measure_inter_preimage_eq_mul A B hA hB, smul_apply, smul_eq_mul,
    Measure.map_apply hX hA, mul_comm]

omit [IsProbabilityMeasure Q] in
lemma indep_of_restricted (hX : Measurable X) (h : ∀ B : Set F, MeasurableSet B →
    (Q.restrict (Z ⁻¹' B)).map X = Q (Z ⁻¹' B) • Q.map X) :
    IndepFun X Z Q := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.2
  intro A B hA hB
  rw [← Measure.restrict_apply (hX hA), ← Measure.map_apply hX hA,
    h B hB, smul_apply, smul_eq_mul, Measure.map_apply hX hA, mul_comm]

theorem future_indep (hX : Measurable X) (hZ : Measurable Z)
    (h : IndepFun X Z Q) {L : Kernel E S} [IsMarkovKernel L]
    (hκ : ∀ ω, κ ω = L (X ω)) :
    IndepFun (fun z : Ω × S ↦ (X z.1,z.2)) (fun z ↦ Z z.1) (Q ⊗ₘ κ) := by
  have hm : Measurable (fun z : Ω × S ↦ (X z.1,z.2)) :=
    (hX.comp measurable_fst).prodMk measurable_snd
  apply indep_of_restricted hm
  intro B hB
  have he : (fun z : Ω × S ↦ Z z.1) ⁻¹' B = Prod.fst ⁻¹' (Z ⁻¹' B) := rfl
  rw [he, restrict_old (hZ hB), push_mark hX (L := L) (Eventually.of_forall hκ),
    restricted_law hX h hB, Measure.compProd_smul_left,
    (retain_old Q κ).measure_preimage (hZ hB).nullMeasurableSet,
    push_mark hX (L := L) (Eventually.of_forall hκ)]

end LSV.Glue
