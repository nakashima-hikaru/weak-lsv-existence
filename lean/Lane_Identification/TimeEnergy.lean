module

public import Lane_Identification.Observe

@[expose] public section

/-!
# §8. Time-probability error of simple sums

The time integral is over (0,t]; the probability space is the original one,
not an independent copy. Block coefficients can be unbounded.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open scoped ENNReal

namespace LSV.Identification

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {T t δ : ℝ} {N : ℕ}

abbrev clock (P : Measure Ω) (t : ℝ) := P.prod (volume.restrict (Ioc (0:ℝ) t))

def cost (P : Measure Ω) (t : ℝ) (f g : Ω → ℝ → ℝ) : ℝ :=
  ∫ ω, (∫ r in Ioc 0 t, (f ω r - g ω r)^2) ∂P

def grid (δ : ℝ) (N : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) (r : ℝ) : ℝ :=
  stair δ N (fun k => X k ω) r

def history (f : Ω → ℝ → ℝ) (δ : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  meanBefore (f ω) δ k

def delay (f : Ω → ℝ → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) (r : ℝ) : ℝ :=
  Lag.lag t (f ω) n r

variable {f g h : Ω → ℝ → ℝ}

lemma cost_nonneg (P : Measure Ω) (t : ℝ) (f g : Ω → ℝ → ℝ) :
    0 ≤ cost P t f g :=
  integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

lemma cost_symm (P : Measure Ω) (t : ℝ) (f g : Ω → ℝ → ℝ) :
    cost P t f g = cost P t g f := by
  exact integral_congr_ae <| Eventually.of_forall fun ω =>
    integral_congr_ae <| Eventually.of_forall fun r => by ring

lemma cost_prod (hf : MemLp (Function.uncurry f) 2 (clock P t))
    (hg : MemLp (Function.uncurry g) 2 (clock P t)) :
    cost P t f g = ∫ p, (f p.1 p.2 - g p.1 p.2)^2 ∂clock P t :=
  (integral_prod _ (hf.sub hg).integrable_sq).symm

lemma rough_triangle {α : Type} [MeasurableSpace α] {μ : Measure α}
    {F G H : α → ℝ} (hf : MemLp F 2 μ) (hg : MemLp G 2 μ) (hh : MemLp H 2 μ) :
    (∫ a, (F a - H a)^2 ∂μ) ≤
      2 * (∫ a, (F a - G a)^2 ∂μ) + 2 * (∫ a, (G a - H a)^2 ∂μ) := by
  have hfg : Integrable (fun a => (F a - G a)^2) μ := (hf.sub hg).integrable_sq
  have hgh : Integrable (fun a => (G a - H a)^2) μ := (hg.sub hh).integrable_sq
  have hfh : Integrable (fun a => (F a - H a)^2) μ := (hf.sub hh).integrable_sq
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hfg.const_mul 2) (hgh.const_mul 2)]
  exact integral_mono hfh ((hfg.const_mul 2).add (hgh.const_mul 2))
    (fun a => by nlinarith [sq_nonneg (F a - 2*G a + H a)])

lemma cost_triangle (hf : MemLp (Function.uncurry f) 2 (clock P t))
    (hg : MemLp (Function.uncurry g) 2 (clock P t))
    (hh : MemLp (Function.uncurry h) 2 (clock P t)) :
    cost P t f h ≤ 2 * cost P t f g + 2 * cost P t g h := by
  rw [cost_prod hf hh, cost_prod hf hg, cost_prod hg hh]
  exact rough_triangle hf hg hh

lemma history_meas (hm : Measurable (Function.uncurry f)) (δ : ℝ) (k : ℕ) :
    Measurable (history f δ k) :=
  mean_meas hm δ k

lemma path_memLp (hm : Measurable (Function.uncurry f))
    (hi : MemLp (Function.uncurry f) 2 (clock P t)) :
    ∀ᵐ ω ∂P, MemLp (f ω) 2 (volume.restrict (Ioc 0 t)) := by
  filter_upwards [hi.integrable_sq.prod_right_ae] with ω hω
  have hf : Measurable (f ω) := hm.comp (measurable_const.prodMk measurable_id)
  exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hω

lemma history_memLp (hm : Measurable (Function.uncurry f))
    (hi : MemLp (Function.uncurry f) 2 (clock P t))
    (hδ : 0 < δ) (hT : node δ N ≤ t) {k : ℕ} (hk : k < N) :
    MemLp (history f δ k) 2 P := by
  rw [memLp_two_iff_integrable_sq (history_meas hm δ k).aestronglyMeasurable]
  apply (hi.integrable_sq.integral_prod_left.div_const δ).mono'
    ((history_meas hm δ k).pow_const 2).aestronglyMeasurable
  filter_upwards [path_memLp hm hi] with ω hω
  simp only [Real.norm_eq_abs,abs_pow,sq_abs]
  cases k with
  | zero =>
    simp only [history, meanBefore, ite_true, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) hδ.le
  | succ k =>
    have hh : Lag.B δ k ⊆ Ioc 0 t :=
      (Lag.subset hδ.le (Nat.lt_of_succ_lt hk)).trans (Ioc_subset_Ioc_right hT)
    rw [le_div_iff₀' hδ]
    have h1 : IntegrableOn (f ω) (Ioc 0 t) := hω.integrable (by norm_num)
    have h2 : IntegrableOn (fun r => f ω r ^ 2) (Ioc 0 t) := hω.integrable_sq
    simp only [history,Lag.average_succ]
    exact (Lag.square_mean hδ (h1.mono_set hh) (h2.mono_set hh)).trans
      (integral_mono_measure (Measure.restrict_mono_set volume hh)
        (Eventually.of_forall fun _ => sq_nonneg _) h2)

omit [MeasurableSpace Ω] in
lemma grid_square (X : ℕ → Ω → ℝ) (hδ : 0 ≤ δ) (N : ℕ) (ω : Ω) :
    IntegrableOn (fun r => grid δ N X ω r ^ 2) (Lag.span δ N) ∧
    (∫ r in Lag.span δ N, grid δ N X ω r ^ 2) =
      ∑ k ∈ Finset.range N, (X k ω)^2 * δ := by
  have he (k : ℕ) (hk : k < N) :
      EqOn (fun _ => X k ω ^ 2) (fun r => grid δ N X ω r ^ 2) (Lag.B δ k) :=
    fun _ hr => congrArg (fun z : ℝ => z^2)
      (stair_eq hδ hk hr (fun k => X k ω)).symm
  have hi (k : ℕ) (hk : k < N) :
      IntegrableOn (fun r => grid δ N X ω r ^ 2) (Lag.B δ k) :=
    (integrableOn_const (C := X k ω ^ 2) (s := Lag.B δ k)
      (by rw [Lag.B,Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).congr_fun
        (he k hk) (Lag.measurable_B δ k)
  obtain ⟨hi',hp⟩ := Lag.partition hδ hi
  refine ⟨hi',hp.trans ?_⟩
  apply Finset.sum_congr rfl
  intro k hk
  rw [← setIntegral_congr_fun (Lag.measurable_B _ _) (he k (Finset.mem_range.mp hk)),
    setIntegral_const,Lag.length hδ,smul_eq_mul,mul_comm]

omit [IsFiniteMeasure P] in
lemma grid_memLp {X : ℕ → Ω → ℝ} (hδ : 0 ≤ δ) (he : node δ N = t)
    (hm : ∀ k < N, Measurable (X k)) (hi : ∀ k < N, MemLp (X k) 2 P) :
    MemLp (Function.uncurry (grid δ N X)) 2 (clock P t) := by
  have hg : Measurable (Function.uncurry (grid δ N X)) := stair_meas hm δ
  rw [memLp_two_iff_integrable_sq hg.aestronglyMeasurable,
    integrable_prod_iff (hg.pow_const 2).aestronglyMeasurable]
  have hall (ω : Ω) := grid_square X hδ N ω
  have he' : (N:ℝ)*δ = t := he
  simp only [Lag.span,he'] at hall
  refine ⟨Eventually.of_forall fun ω => (hall ω).1, ?_⟩
  simp only [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_pow,sq_abs]
  simp_rw [fun ω => (hall ω).2]
  exact integrable_finsetSum _ fun k hk =>
    (hi k (Finset.mem_range.mp hk)).integrable_sq.mul_const δ

omit [MeasurableSpace Ω] in
lemma grid_sub (X Y : ℕ → Ω → ℝ) (δ : ℝ) (N : ℕ) (ω : Ω) (r : ℝ) :
    grid δ N (X-Y) ω r = grid δ N X ω r - grid δ N Y ω r := by
  simp only [grid,stair,← Finset.sum_sub_distrib,Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hr : r ∈ Lag.B δ k <;> simp [hr]

theorem integralSum_distance {S : Basis} {W : Proc S ℝ}
    (hW : IsBrownian S T W) (hδ : 0 ≤ δ) (he : node δ N = t) (ht : t ≤ T)
    {X Y : ℕ → S.Ω → ℝ}
    (hm : ∀ k < N, KnownAt S (node δ k) (X k)) (hi : ∀ k < N, MemLp (X k) 2 S.P)
    (hn : ∀ k < N, KnownAt S (node δ k) (Y k)) (hj : ∀ k < N, MemLp (Y k) 2 S.P) :
    MemLp (integralSum W δ N X) 2 S.P ∧ MemLp (integralSum W δ N Y) 2 S.P ∧
    (∫ ω, (integralSum W δ N X ω - integralSum W δ N Y ω)^2 ∂S.P) =
      cost S.P t (grid δ N X) (grid δ N Y) := by
  have hT := he.le.trans ht
  refine ⟨(integralSum_isometry_ae hW hδ hT hm hi).1,
    (integralSum_isometry_ae hW hδ hT hn hj).1, ?_⟩
  have hd (k : ℕ) (hk : k < N) : MemLp ((X-Y) k) 2 S.P := (hi k hk).sub (hj k hk)
  have hiso := (integralSum_isometry_ae (X := X-Y) hW hδ hT
    (fun k hk => (hm k hk).sub (hn k hk)) hd).2
  have hsq (ω : S.Ω) := (grid_square (X-Y) hδ N ω).2
  have he' : (N:ℝ)*δ = t := he
  simp only [Lag.span,he'] at hsq
  rw [integralSum_sub] at hiso
  rw [hiso]
  unfold cost
  simp_rw [← grid_sub,hsq]
  rw [integral_finsetSum _ (fun k hk =>
    (hd k (Finset.mem_range.mp hk)).integrable_sq.mul_const δ)]
  exact Finset.sum_congr rfl fun k _ => (integral_mul_const _ _).symm

end LSV.Identification
