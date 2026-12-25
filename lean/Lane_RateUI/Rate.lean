module

public import Lane_RateUI.Split

@[expose] public section

/-! §7 (rateUI). This argument is independent of any coupling of the
different approximating spaces beyond preservation of the common base law. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop


variable {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
  {P : (j : ℕ) → Measure (Ω j)} [∀ j, IsProbabilityMeasure (P j)]
  {ℱ : (j : ℕ) → Filtration I (inferInstance : MeasurableSpace (Ω j))}
  {X : (j : ℕ) → Ω j → SkorokhodD01}

/-- (refUI), to be supplied by the Bernstein identity. -/
def RefUI (P : (j : ℕ) → Measure (Ω j)) (A : (j : ℕ) → Ω j × ℝ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ L : ℝ, 0 < L ∧
    ∀ j, (∫ x, tail (A j) L x ∂(P j).prod dt₁) ≤ e

/-- (rateUI) for the predictable bracket rate. -/
def BracketUI (D : ∀ j, Dynamics (P j) (ℱ j) (X j)) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ L : ℝ, 0 < L ∧
    ∀ j, (∫ ω, rateTail ((D j).a ω) L ∂P j) ≤ e

theorem bracket_le_rate (D : ∀ j, Dynamics (P j) (ℱ j) (X j)) (j : ℕ)
    {K : ℝ} (hk : 0 < K) :
    (∫ ω, rateTail ((D j).a ω) (2*K) ∂P j) ≤ 2 * ∫ ω, rateTail ((D j).d ω) K ∂P j := by
  have hi : Integrable (tail (Function.uncurry (D j).a) (2*K)) ((P j).prod dt₁) :=
    (D j).integrable_a.indicator₀ (nullMeasurableSet_lt aemeasurable_const
      (D j).integrable_a.aestronglyMeasurable.aemeasurable)
  have hd : Integrable (tail (Function.uncurry (D j).d) K) ((P j).prod dt₁) :=
    tail_int (D j).integrable_d (D j).measurable_d _
  have hu : (∫ x, tail (Function.uncurry (D j).a) (2*K) x ∂(P j).prod dt₁)
      ≤ ∫ x, 2 * tail (Function.uncurry (D j).d) K x ∂(P j).prod dt₁ := by
    apply integral_mono hi (hd.const_mul _)
    intro x
    have hh := (D j).bracket_le x.1 x.2
    change tail _ _ x ≤ 2 * tail _ _ x
    have hn := tail_nn (f:=Function.uncurry (D j).d) hk.le x
    unfold tail Function.uncurry at *
    split
    · next h =>
      rw [ite_eq_left (show K < (D j).d x.1 x.2 by linarith)]
      exact hh
    · exact mul_nonneg (by norm_num) hn
  rw [integral_const_mul,integral_prod _ hi,integral_prod _ hd] at hu
  exact hu

theorem bracketUI_of_rateUI (D : ∀ j, Dynamics (P j) (ℱ j) (X j)) (hui : RateUI D) :
    BracketUI D := by
  intro e he
  obtain ⟨K,hK,h⟩ := hui (e/2) (half_pos he)
  exact ⟨2*K,by positivity,fun j => (bracket_le_rate D j hK).trans (by linarith [h j])⟩

variable {Z : Type*} [MeasurableSpace Z] {Q : Measure Z} [IsFiniteMeasure Q]
  {B : (j : ℕ) → Ω j → Z}
  {A m : (j : ℕ) → Ω j × ℝ → ℝ}

theorem rateUI (D : ∀ j, Dynamics (P j) (ℱ j) (X j)) (S : Steps Q)
    (hb : ∀ j, MeasurePreserving (B j) (P j) Q)
    (h : ∀ j, Means ((P j).prod dt₁) (stepAt S j (B j)) (Function.uncurry (D j).d)
      (A j) (m j))
    (ha : RefUI P A)
    {Λ : ℝ} (hm : ∀ j, (∫ p, Function.uncurry (D j).d p ∂rateLaw (P j)) ≤ Λ) :
    RateUI D := by
  intro e he
  have hq : 0 < e/4 := by positivity
  obtain ⟨L,hL,ht⟩ := ha _ hq
  obtain ⟨K,hK,hp⟩ := S.normalized_pen (by positivity : 0 < e/4 / (4*L))
  obtain ⟨C₀,hC,hu⟩ := normalizer_small S Λ hq
  have hk := zero_lt_one.trans_le hK
  have hc := zero_lt_one.trans_le hC
  let R := 2 * (L * (4*K) * C₀)
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨N,hN,hn⟩ := S.normalized_pen (by positivity : 0 < e/4 / R)
  refine ⟨R*N, mul_pos hr (zero_lt_one.trans_le hN),fun j => ?_⟩
  have h1 := (le_div_iff₀ (by positivity : 0 < 4*L)).mp (hp j)
  have h2 := (le_div_iff₀ hr).mp (hn j)
  unfold R at h2
  exact (rate_split (D j) S j (hb j) (h j) (hm j) hL hk hc
    (zero_lt_one.trans_le hN)).trans (by linarith [ht j])

omit [IsFiniteMeasure Q] [∀ j, IsProbabilityMeasure (P j)] in
/-- Formula (gridmass) in conditional form. Only a row-test equality on
the positive ratio set is needed (both rates vanish elsewhere). -/
theorem gridmass (D : ∀ j, Dynamics (P j) (ℱ j) (X j)) (S : Steps Q)
    (B : (j : ℕ) → Ω j → Z)
    (h : ∀ j, Means ((P j).prod dt₁) (stepAt S j (B j)) (Function.uncurry (D j).d)
      (A j) (m j)) (j : ℕ) :
    (∫ p, Function.uncurry (D j).d p ∂rateLaw (P j)) =
      ∫ p, A j p ∂(P j).prod dt₁ := by
  refine Eq.trans ?_ ((h j).test_d 0 |>.trans ?_)
  · apply integral_congr_ae (μ := (P j).prod dt₁)
    filter_upwards [(h j).factor] with p hf
    rw [Set.indicator_apply]
    split
    · rfl
    · next ht =>
      have hx : A j p / m j p ≤ 0 := le_of_not_gt ht
      exact le_antisymm (hf.le.trans (mul_nonpos_of_nonpos_of_nonneg hx (step_pos S j (B j) p).le))
        ((D j).nonnegative _ _)
  · apply integral_congr_ae
    filter_upwards [(h j).factor, (h j).positive_m] with p hf hm
    rw [Set.indicator_apply]
    split
    · rfl
    · next ht =>
      have h0 : 0 ≤ A j p / m j p := by
        apply nonneg_of_mul_nonneg_left _ (step_pos S j (B j) p)
        rw [← hf]
        exact (D j).nonnegative _ _
      have he := le_antisymm (le_of_not_gt (show ¬ 0 < A j p / m j p from ht)) h0
      exact ((div_eq_zero_iff.mp he).resolve_right hm.ne').symm

end LSV.RateControl
