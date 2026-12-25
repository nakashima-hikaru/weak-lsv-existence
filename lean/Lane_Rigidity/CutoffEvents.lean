/-
§8. The prelimit exceptional sets have uniformly small mass. The
common pathwise normalizer need not have a finite first moment.
-/
module

public import Lane_Rigidity.Cutoff

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology unitInterval

namespace LSV.RateApprox
open RateControl Young GridStop

variable {E Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]
  {P : Measure E} [IsProbabilityMeasure P] {Q : Measure Z} [IsFiniteMeasure Q]

theorem source_large_bound (S : Steps Q) (j : ℕ) {K L : ℝ} (hK : 0 < K) :
    (∫ x, event {y : Z × ℝ | L * (K+1) < S.step j y.1 y.2} x ∂Q.prod dt₁) ≤
      (∫ x, if L < S.C x.1 then (1:ℝ) else 0 ∂Q.prod dt₁)
        + ∫ x, pen K (S.normalized (S.step j) x) ∂Q.prod dt₁ := by
  have hLset : MeasurableSet {y : Z × ℝ | L < S.C y.1} :=
    measurableSet_lt measurable_const (S.measurable_C.comp measurable_fst)
  have hKset : MeasurableSet {y : Z × ℝ | L * (K+1) < S.step j y.1 y.2} :=
    measurableSet_lt measurable_const (S.measurable_step j)
  have hL : Integrable (fun x => if L < S.C x.1 then (1:ℝ) else 0) (Q.prod dt₁) := by
    have h := event_int (μ := Q.prod dt₁) hLset
    exact h.congr (Eventually.of_forall fun x => by simp [event,indicator_apply])
  have hi := pen_int (S.integrable_step_div j) K
  rw [← integral_add hL hi]
  apply integral_mono (event_int hKset) (hL.add hi)
  intro x
  change event _ x ≤ (if L < S.C x.1 then (1:ℝ) else 0) + pen K (S.step j x.1 x.2 / S.C x.1)
  rw [event,indicator_apply]
  by_cases h : L < S.C x.1
  · rw [ite_eq_left h]
    split <;> linarith [pen_nonneg K (S.step j x.1 x.2 / S.C x.1)]
  rw [ite_eq_right h,zero_add]
  split
  · next hv =>
    have hv' : L * (K+1) < S.step j x.1 x.2 := hv
    have hs : K+1 < S.step j x.1 x.2 / S.C x.1 := by
      rw [lt_div_iff₀ (S.C_pos _),mul_comm]
      exact (mul_le_mul_of_nonneg_right (le_of_not_gt h) (by positivity : 0 ≤ K+1)).trans_lt hv'
    linarith [pen_hi K (S.step j x.1 x.2 / S.C x.1)]
  · exact pen_nonneg _ _

theorem pull_large (S : Steps Q) (j : ℕ) {B : E → Z} (hb : MeasurePreserving B P Q)
    {K L : ℝ} (hK : 0 < K) :
    (∫ x, event {y | L * (K+1) < stepAt S j B y} x ∂P.prod dt₁) ≤
      (∫ x, if L < S.C x.1 then (1:ℝ) else 0 ∂Q.prod dt₁)
        + ∫ x, pen K (S.normalized (S.step j) x) ∂Q.prod dt₁ := by
  have hKset : MeasurableSet {y : Z × ℝ | L * (K+1) < S.step j y.1 y.2} :=
    measurableSet_lt measurable_const (S.measurable_step j)
  refine le_trans ?_ (source_large_bound (L := L) S j hK)
  rw [← pull_integral (hb.prod (MeasurePreserving.id dt₁)) (event_int hKset)]
  apply le_of_eq
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp [event,indicator_apply,stepAt]

variable {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
  {p : (j : ℕ) → Measure (Ω j)} [∀ j, IsProbabilityMeasure (p j)]
  {B : (j : ℕ) → Ω j → Z} {d A m : (j : ℕ) → Ω j × ℝ → ℝ}

theorem uniform_bad_sets (S : Steps Q)
    (hb : ∀ j, MeasurePreserving (B j) (p j) Q)
    (h : ∀ j, Means ((p j).prod dt₁) (stepAt S j (B j)) (d j) (A j) (m j))
    {e : ℝ} (he : 0 < e) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ j,
      (∫ x, event {y | m j y < δ} x ∂(p j).prod dt₁)
      + (∫ x, event {y | K < stepAt S j (B j) y} x ∂(p j).prod dt₁) ≤ e := by
  obtain ⟨K,hK,hp⟩ := S.normalized_pen (e := e/6) (by positivity)
  have hk := zero_lt_one.trans_le hK
  have ht := mass_lim (μ := Q.prod dt₁) (S.measurable_C.comp measurable_fst)
  obtain ⟨n,hn,hm⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually_lt_const (by positivity : 0 < e/6))).exists
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨1 / (4*K), n * (K+1), by positivity, by positivity,fun j => ?_⟩
  have hu := pull_large (L := (n:ℝ)) S j (hb j) hk
  have hl := pull_small S j (hb j) (h j) hk
  change (∫ x, if (n:ℝ) < S.C x.1 then (1:ℝ) else 0 ∂Q.prod dt₁) < e/6 at hm
  exact (add_le_add hl hu).trans (by linarith [hp j])

theorem ui_of_rateUI
    {ℱ : (j : ℕ) → Filtration I (inferInstance : MeasurableSpace (Ω j))}
    {X : (j : ℕ) → Ω j → SkorokhodD01}
    (D : ∀ j, Dynamics (p j) (ℱ j) (X j))
    (h : RateUI D) :
    RefUI p (fun j => Function.uncurry (D j).d) := by
  intro e he
  obtain ⟨K,hK,hK'⟩ := h e he
  refine ⟨K,hK,fun j => ?_⟩
  have hi := tail_int (D j).integrable_d (D j).measurable_d K
  rw [integral_prod _ hi]
  exact hK' j

end LSV.RateApprox
