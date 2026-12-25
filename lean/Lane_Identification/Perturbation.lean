module

public import Lane_Identification.GridCross

@[expose] public section

/-!
# §8. L¹ and L² perturbations of the two sides of (square)

Only a capped test of the left side is needed. This avoids assuming any
uniform integrability for its square or any coupling of the grid laws with
the limiting law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open scoped ENNReal BoundedContinuousFunction

namespace LSV.Identification

variable {B t T α : ℝ}

lemma cap_le (hB : 0 ≤ B) (x y : ℝ) :
    min (x^2) B - min (y^2) B ≤ 2 * √B * |x-y| := by
  have h1 : |(|x| - |y|)| ≤ |x-y| := abs_abs_sub_abs_le_abs_sub x y
  have h2 : 0 ≤ √B := Real.sqrt_nonneg _
  by_cases h : y^2 ≤ B
  · rw [min_eq_left h]
    have hy : |y| ≤ √B := (Real.le_sqrt (abs_nonneg _) hB).mpr (by rwa [sq_abs])
    let u := min |x| (√B)
    have hu : u ≤ √B := min_le_right _ _
    have hp : 0 ≤ u := le_min (abs_nonneg _) h2
    have hx : min (x^2) B ≤ u^2 := by
      unfold u
      rcases le_total |x| (√B) with hh|hh
      · rw [min_eq_left hh,sq_abs]
        exact min_le_left _ _
      · rw [min_eq_right hh,Real.sq_sqrt hB]
        exact min_le_right _ _
    have hm : u - |y| ≤ |x-y| :=
      (sub_le_sub_right (min_le_left _ _) _).trans ((le_abs_self _).trans h1)
    have hmul := mul_le_mul hm (show u + |y| ≤ 2 * √B by linarith) (by positivity) (abs_nonneg _)
    nlinarith [sq_abs y]
  · rw [min_eq_right (le_of_not_ge h)]
    exact le_trans (sub_nonpos.mpr (min_le_right _ _)) (by positivity)

lemma cap_dist (hB : 0 ≤ B) (x y : ℝ) :
    |min (x^2) B - min (y^2) B| ≤ 2 * √B * |x-y| := by
  rw [abs_sub_le_iff]
  exact ⟨cap_le hB x y,by simpa [abs_sub_comm y x] using cap_le hB y x⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Ω → ℝ} {f g d u v : Ω × ℝ → ℝ}

def bill (t : ℝ) (S : Ω → ℝ) (d : Ω × ℝ → ℝ) (ω : Ω) :=
  S ω + ∫ s in Ioc 0 t, d (ω,s)

def score (P : Measure Ω) (t B : ℝ) (S : Ω → ℝ) (d : Ω × ℝ → ℝ) :=
  ∫ ω, min ((bill t S d ω)^2) B ∂P

def energy (P : Measure Ω) (t : ℝ) (f g : Ω × ℝ → ℝ) :=
  ∫ p, (f p - g p)^2 ∂segmentLaw P 0 t

def deltaOne (P : Measure Ω) (t : ℝ) (d u : Ω × ℝ → ℝ) :=
  ∫ p, |d p - u p| ∂segmentLaw P 0 t

lemma segment_mono (P : Measure Ω) (ht : t ≤ T) :
    segmentLaw P 0 t ≤ segmentLaw P 0 T :=
  Measure.prod_mono le_rfl (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right ht))

lemma bill_int (hS : Measurable S) (hd : Integrable d (segmentLaw P 0 t))
    (hB : 0 ≤ B) :
    Integrable (fun ω => min ((bill t S d ω)^2) B) P := by
  have hh : AEStronglyMeasurable (bill t S d) P :=
    hS.aestronglyMeasurable.add hd.integral_prod_left.aestronglyMeasurable
  have hi : AEMeasurable (fun ω => min ((bill t S d ω)^2) B) P :=
    (hh.aemeasurable.pow_const 2).min aemeasurable_const
  refine (integrable_const B).mono' hi.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (le_min (sq_nonneg _) hB)]
  exact min_le_right _ _

lemma score_dist (hS : Measurable S) (hd : Integrable d (segmentLaw P 0 T))
    (hu : Integrable u (segmentLaw P 0 T)) (ht : t ≤ T) (hB : 0 ≤ B) :
    |score P t B S d - score P t B S u| ≤ 2 * √B * deltaOne P T d u := by
  have ml := segment_mono P ht
  have h1 := hd.mono_measure ml
  have h2 := hu.mono_measure ml
  have h3 : Integrable (fun p => |d p - u p|) (segmentLaw P 0 T) := (hd.sub hu).abs
  have h4 := h3.mono_measure ml
  unfold score deltaOne
  rw [← integral_sub (bill_int hS h1 hB) (bill_int hS h2 hB)]
  apply le_trans abs_integral_le_integral_abs
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (integral_mono_measure ml (Eventually.of_forall fun _ => abs_nonneg _) h3) (by positivity))
  rw [integral_prod _ h4,← integral_const_mul]
  apply integral_mono_ae ((bill_int hS h1 hB).sub (bill_int hS h2 hB)).abs
    (h4.integral_prod_left.const_mul _)
  filter_upwards [h1.prod_right_ae,h2.prod_right_ae] with ω hω hω'
  refine (cap_dist hB (bill t S d ω) (bill t S u ω)).trans ?_
  unfold bill
  rw [add_sub_add_left_eq_sub,← integral_sub hω hω']
  exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)

lemma square_young (hα : 0 < α) (x y z : ℝ) :
    (x-z)^2 ≤ (1+α)*(y-z)^2 + (1+α⁻¹)*(x-y)^2 := by
  rw [← mul_le_mul_iff_right₀ hα]
  field_simp
  nlinarith [sq_nonneg (x-y-α*(y-z))]

omit [IsProbabilityMeasure P] in
lemma energy_young (hα : 0 < α) (ht : t ≤ T)
    (hf : MemLp f 2 (segmentLaw P 0 T)) (hu : MemLp u 2 (segmentLaw P 0 T))
    (hg : MemLp g 2 (segmentLaw P 0 t)) :
    energy P t f g ≤ (1+α) * energy P t u g + (1+α⁻¹)*energy P T f u := by
  have ml := segment_mono P ht
  have h1 := hf.mono_measure ml
  have h2 := hu.mono_measure ml
  have h3 : Integrable (fun p => (f p-u p)^2) (segmentLaw P 0 T) := (hf.sub hu).integrable_sq
  have h4 : Integrable (fun p => (u p-g p)^2) (segmentLaw P 0 t) := (h2.sub hg).integrable_sq
  unfold energy
  apply le_trans (b := (1+α)*(∫ p, (u p - g p)^2 ∂segmentLaw P 0 t) +
    (1+α⁻¹)*(∫ p, (f p - u p)^2 ∂segmentLaw P 0 t))
  · rw [← integral_const_mul,← integral_const_mul,← integral_add (h4.const_mul (1+α))
      ((h3.mono_measure ml).const_mul (1+α⁻¹))]
    exact integral_mono (h1.sub hg).integrable_sq
      ((h4.const_mul _).add ((h3.mono_measure ml).const_mul _))
      (fun _ => square_young hα _ _ _)
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (integral_mono_measure ml (Eventually.of_forall fun _ => sq_nonneg _) h3) (by positivity))

lemma energy_symm (P : Measure Ω) (t : ℝ) (f g : Ω × ℝ → ℝ) :
    energy P t f g = energy P t g f := by
  exact integral_congr_ae (Eventually.of_forall fun p => by ring)

/-- A deterministic three-error estimate. `A'`, `E'` are the
approximating functionals under their own grid laws. -/
lemma transfer_helper {A E : ℝ} {Aₙ Eₙ : ℕ → ℝ} {K L : ℝ}
    (hL : 0 ≤ L)
    (hgrid : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, Aₙ j ≤ Eₙ j + ε)
    (happ : ∀ ε : ℝ, 0 < ε →
      ∃ (X Y : ℕ → ℝ) (x y : ℝ), Tendsto X atTop (𝓝 x) ∧ Tendsto Y atTop (𝓝 y) ∧
        A ≤ x + K*ε ∧ y ≤ L*E + K*ε ∧
        ∀ᶠ j in atTop, X j ≤ Aₙ j + K*ε ∧ Eₙ j ≤ L*Y j + K*ε) :
    A ≤ L * (L * E) := by
  have h (ε : ℝ) (he : 0 < ε) :
      A ≤ L * (L*E + K*ε) + K*ε + ε + K*ε + K*ε := by
    obtain ⟨X,Y,x,y,hx,hy,ha,hb,hw⟩ := happ ε he
    have hh : x ≤ L*y + K*ε + ε + K*ε := by
      apply le_of_tendsto_of_tendsto hx
        ((((hy.const_mul L).add_const (K*ε)).add_const ε).add_const (K*ε))
      filter_upwards [hw,hgrid ε he] with j hj hk
      exact hj.1.trans (add_le_add (hk.trans (add_le_add hj.2 le_rfl)) le_rfl)
    exact ha.trans (add_le_add (hh.trans (by gcongr)) le_rfl)
  have hx : Tendsto (fun ε : ℝ => L * (L*E + K*ε) + K*ε + ε + K*ε + K*ε)
      (𝓝[>] (0:ℝ)) (𝓝 (L*(L*E))) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun ε : ℝ => L * (L*E + K*ε) + K*ε + ε + K*ε + K*ε)
      by fun_prop).continuousWithinAt (s := Ioi 0) (x := 0)
  exact ge_of_tendsto hx (eventually_mem_nhdsWithin.mono fun ε he => h ε he)

variable {Γ : ℕ → Type*} [∀ j, MeasurableSpace (Γ j)]
  {μ : (j : ℕ) → Measure (Γ j)} [∀ j, IsProbabilityMeasure (μ j)]
  {F : (j : ℕ) → Γ j → ℝ} {D A G : (j : ℕ) → Γ j × ℝ → ℝ}

/-- The rate data needed for one bounded test at one dyadic horizon.
The approximating pairs may depend on ε. They enter only through ordinary
bounded-test convergence and the two errors `fluxlimit` and `sqrtApprox`. -/
def MatchedApproximations (μ : (j : ℕ) → Measure (Γ j)) (P : Measure Ω)
    (T t B : ℝ) (F : (j : ℕ) → Γ j → ℝ) (S : Ω → ℝ)
    (D A G : (j : ℕ) → Γ j × ℝ → ℝ) (d f g : Ω × ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (U V : (j : ℕ) → Γ j × ℝ → ℝ) (u v : Ω × ℝ → ℝ),
    Integrable u (segmentLaw P 0 T) ∧ MemLp v 2 (segmentLaw P 0 T) ∧
    Tendsto (fun j => score (μ j) t B (F j) (U j)) atTop (𝓝 (score P t B S u)) ∧
    Tendsto (fun j => energy (μ j) t (V j) (G j)) atTop (𝓝 (energy P t v g)) ∧
    ∀ᶠ j in atTop,
      Integrable (U j) (segmentLaw (μ j) 0 T) ∧ MemLp (V j) 2 (segmentLaw (μ j) 0 T) ∧
      deltaOne (μ j) T (D j) (U j) + deltaOne P T d u ≤ ε ∧
      energy (μ j) T (A j) (V j) + energy P T f v ≤ ε

lemma energy_nonneg (P : Measure Ω) (t : ℝ) (f g : Ω × ℝ → ℝ) :
    0 ≤ energy P t f g := integral_nonneg fun _ => sq_nonneg _

lemma deltaOne_nonneg (P : Measure Ω) (t : ℝ) (f g : Ω × ℝ → ℝ) :
    0 ≤ deltaOne P t f g := integral_nonneg fun _ => abs_nonneg _

theorem MatchedApproximations.transfer
    (ha : MatchedApproximations μ P T t B F S D A G d f g)
    (ht : t ≤ T) (hB : 0 ≤ B)
    (hS : Measurable S) (hd : Integrable d (segmentLaw P 0 T))
    (hf : MemLp f 2 (segmentLaw P 0 T)) (hg : MemLp g 2 (segmentLaw P 0 t))
    (hpre : ∀ᶠ j in atTop, Measurable (F j) ∧ Integrable (D j) (segmentLaw (μ j) 0 T) ∧
        MemLp (A j) 2 (segmentLaw (μ j) 0 T) ∧ MemLp (G j) 2 (segmentLaw (μ j) 0 t))
    (hgrid : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      score (μ j) t B (F j) (D j) ≤ energy (μ j) t (A j) (G j) + ε) :
    score P t B S d ≤ energy P t f g := by
  have h (α : ℝ) (hα : 0 < α) :
      score P t B S d ≤ (1+α) * ((1+α) * energy P t f g) := by
    let K := 2 * √B + (1+α⁻¹)
    have hK : 2 * √B ≤ K := le_add_of_nonneg_right (by positivity)
    have hK' : 1 + α⁻¹ ≤ K := le_add_of_nonneg_left (by positivity)
    apply transfer_helper (K := K) (by positivity) hgrid
    intro ε he
    obtain ⟨U,V,u,v,hu,hv,hx,hy,hq⟩ := ha ε he
    refine ⟨_,_,_,_,hx,hy,?_,?_,?_⟩
    · obtain ⟨j,_,_,hj,_⟩ := hq.exists
      have hl : deltaOne P T d u ≤ ε := (le_add_of_nonneg_left
        (deltaOne_nonneg (μ j) T (D j) (U j))).trans hj
      have hm := (le_abs_self _).trans (score_dist hS hd hu ht hB)
      exact (sub_le_iff_le_add'.mp (hm.trans (mul_le_mul hK hl
        (deltaOne_nonneg _ _ _ _) (by unfold K; positivity))))
    · obtain ⟨j,_,_,_,hj⟩ := hq.exists
      have hl : energy P T v f ≤ ε := (energy_symm P T v f).le.trans
        ((le_add_of_nonneg_left (energy_nonneg (μ j) T (A j) (V j))).trans hj)
      exact (energy_young hα ht hv hf hg).trans (add_le_add le_rfl
        (mul_le_mul hK' hl (energy_nonneg _ _ _ _) (by unfold K; positivity)))
    filter_upwards [hpre,hq] with j hp hr
    obtain ⟨hm,hD,hA,hG⟩ := hp
    obtain ⟨hU,hV,hr',hr''⟩ := hr
    constructor
    · have hl := (le_add_of_nonneg_right (deltaOne_nonneg P T d u)).trans hr'
      have hs := score_dist hm hD hU ht hB
      rw [abs_sub_comm] at hs
      have hw := (le_abs_self _).trans hs
      exact sub_le_iff_le_add'.mp (hw.trans (mul_le_mul hK hl
        (deltaOne_nonneg _ _ _ _) (by unfold K; positivity)))
    · have hl := (le_add_of_nonneg_right (energy_nonneg P T f v)).trans hr''
      exact (energy_young hα ht hA hV hG).trans (add_le_add le_rfl
        (mul_le_mul hK' hl (energy_nonneg _ _ _ _) (by unfold K; positivity)))
  have hl : Tendsto (fun α : ℝ => (1+α) * ((1+α) * energy P t f g))
      (𝓝[>] (0:ℝ)) (𝓝 (energy P t f g)) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun α : ℝ => (1+α) * ((1+α) * energy P t f g)) by
      fun_prop).continuousWithinAt (s := Ioi 0) (x := 0)
  exact ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun α hα => h α hα)

end LSV.Identification
