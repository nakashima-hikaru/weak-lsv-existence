module

public import Lane_Identification.UsualExistence

public section

/-!
# No additional information on the finite horizon

The product used for stochastic calculus retains exactly the original
information at every time up to and including maturity.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal

namespace LSV.Identification

lemma tailF_zero : tailF 0 = ⊥ := by
  apply le_bot_iff.mp
  refine iSup₂_le ?_
  intro j hj
  have hj' : j = (0:ℝ≥0) := le_antisymm hj (by positivity)
  rw [hj',show gluedWienerProcess 0 = fun _ => (0:ℝ) by
    funext ω
    exact gluedWienerProcess_zero ω,MeasurableSpace.comap_const]

theorem productF_on (S : Basis) {T : ℝ} {t : ℝ≥0} (ht : (t:ℝ) ≤ T) :
    productF S T t = (S.F t).comap (Prod.fst : Expanded S → S.Ω) := by
  change (S.F (clamp T t)).prod (tailF (extra T t)) = _
  rw [extra,Real.toNNReal_of_nonpos (sub_nonpos.mpr ht),tailF_zero,clamp,
    min_eq_left ht,MeasurableSpace.prod,MeasurableSpace.comap_bot,sup_bot_eq]

theorem horizon_event (S : Basis) {T : ℝ} {t : ℝ≥0} (ht : (t:ℝ) ≤ T)
    (E : Set (Expanded S)) :
    MeasurableSet[productF S T t] E ↔
      ∃ A : Set S.Ω, MeasurableSet[S.F t] A ∧ Prod.fst ⁻¹' A = E := by
  rw [productF_on S ht]
  rfl

theorem horizon_no_extra (S : Basis) {T : ℝ} {t : ℝ≥0} (ht : (t:ℝ) ≤ T)
    {f : Expanded S → ℝ} (hf : Measurable[productF S T t] f)
    (ω : S.Ω) (a b : TailSpace) : f (ω,a) = f (ω,b) := by
  obtain ⟨A,_,he⟩ := (horizon_event S ht _).mp (hf (measurableSet_singleton (f (ω,b))))
  have hb : (ω,b) ∈ Prod.fst ⁻¹' A := by rw [he]; exact rfl
  have ha : (ω,a) ∈ Prod.fst ⁻¹' A := hb
  rw [he] at ha
  exact ha

#print axioms tailF_zero
#print axioms productF_on
#print axioms horizon_event
#print axioms horizon_no_extra

end LSV.Identification
