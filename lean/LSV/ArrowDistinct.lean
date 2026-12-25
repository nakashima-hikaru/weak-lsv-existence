module

public import LSV.Campbell

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace LSV.Arrows
variable {E : Type} [MeasurableSpace E] [Nonempty E]

/-! # Almost-sure support and distinct times for the finite arrow cloud. -/

variable (Λ : Measure E) [IsFiniteMeasure Λ]

theorem count_zero (hz : Λ univ = 0) :
    ∀ᵐ ω ∂sample Λ, ω.1 = 0 := by
  obtain ⟨hint, he⟩ := integrable_count Λ
  rw [Measure.real, hz, ENNReal.toReal_zero] at he
  have h := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun ω ↦ Nat.cast_nonneg _)) hint).mp he
  simpa [Filter.EventuallyEq] using h

omit [IsFiniteMeasure Λ] in
theorem sample_ae {p : Sample E → Prop} (hp : MeasurableSet {ω | p ω})
    (h : ∀ n, ∀ᵐ x ∂iid (location Λ) n, p (fill n x)) :
    ∀ᵐ ω ∂sample Λ, p ω := by
  rw [ae_iff, sample, Measure.bind_apply (show MeasurableSet {a | ¬ p a} from hp.compl) Measurable.of_discrete.aemeasurable]
  refine (lintegral_congr ?_).trans lintegral_zero
  intro n
  exact ae_iff.mp ((ae_map_iff (measurable_fill n).aemeasurable hp).mpr (h n))

omit [IsFiniteMeasure Λ] in
theorem location_ae (hz : Λ univ ≠ 0) {p : E → Prop} (hp : ∀ᵐ e ∂Λ, p e) :
    ∀ᵐ e ∂location Λ, p e := by
  rw [location, ite_eq_right hz, ae_iff, smul_apply, smul_eq_mul, ae_iff.mp hp, mul_zero]

theorem sample_all {p : E → Prop} (hp : MeasurableSet {e | p e}) (ha : ∀ᵐ e ∂Λ, p e) :
    ∀ᵐ ω ∂sample Λ, ∀ i : Fin ω.1, p (ω.2 i.val) := by
  by_cases hz : Λ univ = 0
  · filter_upwards [count_zero Λ hz] with ω h i
    exact (Nat.not_lt_zero i.val ((show i.val < ω.1 from i.isLt).trans_le h.le)).elim
  have h : ∀ᵐ ω ∂sample Λ, ∀ i : ℕ, i < ω.1 → p (ω.2 i) := by
    rw [ae_all_iff]
    intro i
    apply sample_ae
    · simp only [imp_iff_not_or]
      exact (measurableSet_lt measurable_const measurable_fst).compl.union
        (hp.preimage ((measurable_pi_apply i).comp measurable_snd))
    intro n
    by_cases hi : i < n
    · have he := (measurePreserving_eval (fun _ : Fin n ↦ location Λ) ⟨i,hi⟩).quasiMeasurePreserving.ae
        (location_ae Λ hz ha)
      filter_upwards [he] with x hx _
      simpa [fill,hi] using hx
    · exact ae_of_all _ (fun _ h' ↦ (hi h').elim)
  filter_upwards [h] with ω h i using h i i.isLt

def DistinctTimes (τ : E → ℝ) (ω : Sample E) : Prop :=
  Function.Injective (fun i : Fin ω.1 ↦ τ (ω.2 i.val))

theorem distinct_times {τ : E → ℝ} (hτ : Measurable τ)
    (hd : ∀ t, ∀ᵐ e ∂Λ, τ e ≠ t) :
    ∀ᵐ ω ∂sample Λ, DistinctTimes τ ω := by
  by_cases hz : Λ univ = 0
  · filter_upwards [count_zero Λ hz] with ω h i
    exact (Nat.not_lt_zero i.val ((show i.val < ω.1 from i.isLt).trans_le h.le)).elim
  have h : ∀ᵐ ω ∂sample Λ, ∀ i j : ℕ, i < ω.1 → j < ω.1 → i ≠ j → τ (ω.2 i) ≠ τ (ω.2 j) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact ae_of_all _ (fun _ _ _ h ↦ (h hij).elim)
    apply sample_ae
    · simp only [show (i ≠ j) ↔ True from iff_true_intro hij, imp_iff_not_or, not_true_eq_false, false_or]
      exact (measurableSet_lt measurable_const measurable_fst).compl.union
        ((measurableSet_lt measurable_const measurable_fst).compl.union
        (measurableSet_eq_fun (show Measurable (fun a : Sample E ↦ τ (a.2 i)) by fun_prop)
          (show Measurable (fun a : Sample E ↦ τ (a.2 j)) by fun_prop)).compl)
    rintro (_ | n)
    · exact ae_of_all _ (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim)
    by_cases hi : i < n+1
    · by_cases hj : j < n+1
      · let a : Fin (n+1) := ⟨i,hi⟩
        let b : Fin (n+1) := ⟨j,hj⟩
        obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (x:=a) (y:=b) (fun e ↦ hij (congrArg Fin.val e))
        let Q := location Λ
        have he : ∀ᵐ z ∂Q.prod (iid Q n), τ (z.2 k) ≠ τ z.1 := by
          have hm : MeasurableSet {z : E × (Fin n → E) | τ (z.2 k) ≠ τ z.1} :=
            (measurableSet_eq_fun (show Measurable (fun z : E × (Fin n → E) ↦ τ (z.2 k)) by fun_prop)
              (show Measurable (fun z : E × (Fin n → E) ↦ τ z.1) by fun_prop)).compl
          apply (Measure.ae_prod_iff_ae_ae hm).mpr
          exact ae_of_all _ (fun e ↦ (measurePreserving_eval (fun _ : Fin n ↦ Q) k).quasiMeasurePreserving.ae
            (location_ae Λ hz (hd (τ e))))
        have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ Q) b
        filter_upwards [hp.quasiMeasurePreserving.ae he] with x hx _ _ _
        change τ (x (b.succAbove k)) ≠ τ (x b) at hx
        rw [hk] at hx
        simpa only [fill,dite_eq_left hi,dite_eq_left hj] using hx
      · exact ae_of_all _ (fun _ _ h' ↦ (hj h').elim)
    · exact ae_of_all _ (fun _ h' ↦ (hi h').elim)
  filter_upwards [h] with ω h i j e
  exact Fin.ext (by_contra (fun hne ↦ h i j i.isLt j.isLt hne e))

end LSV.Arrows
