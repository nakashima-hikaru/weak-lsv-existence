module

public import PaperLib.Probability.SkorokhodSpace.UnitInterval

/-!
# Strip Functionals, Moduli of Continuity, and Arzelà–Ascoli Compactness in $\mathcal{D}[0, 1]$

This module develops strip functionals (`infFunctional`, `supAbsFunctional`) and their Portmanteau
inequalities, Billingsley's three-point and step-partition moduli (`skorokhodModulus3`,
`skorokhodStepModulus`), their comparison and $J_1$-stability, the Arzelà–Ascoli compactness
criterion, and the modulus tightness criterion on `ProbabilityTheory.SkorokhodD01`
($\mathcal{D}[0, 1]$).

## Main declarations

- Strip functionals & Portmanteau: `ProbabilityTheory.infFunctional`,
  `ProbabilityTheory.supAbsFunctional`, `ProbabilityTheory.lipschitzWith_infFunctional`,
  `ProbabilityTheory.lipschitzWith_supAbsFunctional`,
  `ProbabilityTheory.infFunctional_flatRightInterpD01`,
  `ProbabilityTheory.supAbsFunctional_flatRightInterpD01`, `ProbabilityTheory.isClosed_strip_Icc`,
  `ProbabilityTheory.isClosed_strip_Icc_endpoint`, `ProbabilityTheory.isOpen_strip_Ioo`,
  `ProbabilityTheory.isOpen_strip_Ioo_endpoint`,
  `ProbabilityTheory.limsup_measure_strip_Icc_le_of_tendstoInDistribution`,
  `ProbabilityTheory.limsup_measure_strip_Icc_endpoint_le_of_tendstoInDistribution`,
  `ProbabilityTheory.le_liminf_measure_strip_Ioo_of_tendstoInDistribution`,
  `ProbabilityTheory.le_liminf_measure_strip_Ioo_endpoint_of_tendstoInDistribution`.
- Moduli & Arzelà–Ascoli: `ProbabilityTheory.skorokhodModulus3`,
  `ProbabilityTheory.skorokhodStepModulus`,
  `ProbabilityTheory.skorokhodStepModulus_le_of_skorokhodModulus3`,
  `ProbabilityTheory.skorokhodStepModulus_le_of_dist_lt`,
  `ProbabilityTheory.isOpen_skorokhodStepModulus_lt`,
  `ProbabilityTheory.isClosed_skorokhodStepModulus_ge`,
  `ProbabilityTheory.isCompact_of_supAbs_le_and_stepModulus`,
  `ProbabilityTheory.isTightMeasureSet_skorokhodD01_of_modulus`.
-/

@[expose] public section

namespace ProbabilityTheory

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal unitInterval

/-! ### Section 1: Strip Functionals and Portmanteau Inequalities -/

section StripFunctionals

/-- The infimum functional $f \mapsto \inf_{t \in [0, 1]} f(t)$ on `SkorokhodD01`. -/
noncomputable def infFunctional (f : SkorokhodD01) : ℝ := sInf (Set.range f)

lemma infFunctional_def (f : SkorokhodD01) : infFunctional f = sInf (Set.range f) := rfl

lemma infFunctional_le (f : SkorokhodD01) (t : I) : infFunctional f ≤ f t :=
  csInf_le f.bddBelow_range ⟨t, rfl⟩

lemma le_infFunctional {f : SkorokhodD01} {c : ℝ} (hc : ∀ t : I, c ≤ f t) :
    c ≤ infFunctional f :=
  le_csInf (Set.range_nonempty f) (by rintro _ ⟨t, rfl⟩; exact hc t)

@[simp]
lemma infFunctional_const (c : ℝ) : infFunctional (SkorokhodD01.const c) = c :=
  le_antisymm (infFunctional_le _ 0) (le_infFunctional fun _ ↦ le_rfl)

@[simp]
lemma infFunctional_zero : infFunctional 0 = 0 := infFunctional_const 0

/-- Identity $\inf_{t \in [0, 1]} f(t) = -\sup_{t \in [0, 1]} (-f(t))$. -/
lemma infFunctional_eq_neg_supFunctional_neg (f : SkorokhodD01) :
    infFunctional f = -supFunctional (-f) :=
  le_antisymm (le_neg.mpr (supFunctional_le fun t ↦ neg_le_neg (infFunctional_le f t)))
    (le_infFunctional fun t ↦ by have h := le_supFunctional (-f) t; simp at h; linarith)

@[simp]
lemma infFunctional_neg (f : SkorokhodD01) : infFunctional (-f) = -supFunctional f := by
  rw [infFunctional_eq_neg_supFunctional_neg, neg_neg]

/-- The infimum functional `infFunctional` is 1-Lipschitz for $d_{J_1}$. -/
lemma lipschitzWith_infFunctional : LipschitzWith 1 infFunctional :=
  lipschitzWith_iff_dist_le_mul.mpr fun f g ↦ by
    have hneg : dist (-f) (-g) = dist f g := by
      simp only [SkorokhodD01.dist_eq, skorokhodJ1Dist_def]; congr 1; ext lam
      simp only [skorokhodJ1Cost_def, SkorokhodD01.neg_apply]; congr 2; ext t
      rw [show -f (lam t) - -g t = -(f (lam t) - g t) by ring, abs_neg]
    rw [NNReal.coe_one, one_mul, Real.dist_eq, infFunctional_eq_neg_supFunctional_neg f,
      infFunctional_eq_neg_supFunctional_neg g,
      show -supFunctional (-f) - -supFunctional (-g) = -(supFunctional (-f) - supFunctional (-g))
        by ring, abs_neg, ← Real.dist_eq, ← hneg]
    simpa using lipschitzWith_supFunctional.dist_le_mul (-f) (-g)

/-- The infimum functional `infFunctional` is continuous for $d_{J_1}$. -/
@[continuity, fun_prop]
lemma continuous_infFunctional : Continuous infFunctional :=
  lipschitzWith_infFunctional.continuous

/-- Exact evaluation of `infFunctional` on `flatRightInterpD01`. -/
lemma infFunctional_flatRightInterpD01 (f : ℕ → ℝ) (n : ℕ) :
    infFunctional (flatRightInterpD01 f n) = Finset.inf' (Finset.range (n + 1)) (by simp) f := by
  have hneg : -(flatRightInterpD01 f n) = flatRightInterpD01 (fun k ↦ -f k) n := by
    ext t; simp [flatRightInterpD01_apply]
  rw [infFunctional_eq_neg_supFunctional_neg, hneg, supFunctional_flatRightInterpD01]
  exact le_antisymm
    (Finset.le_inf' _ f fun k hk ↦ neg_le.mpr (Finset.le_sup' (fun k ↦ -f k) hk))
    (le_neg.mpr (Finset.sup'_le _ _ fun k hk ↦ neg_le_neg (Finset.inf'_le f hk)))

/-- The supremum-modulus functional $f \mapsto \sup_{t \in [0, 1]} |f(t)|$ on `SkorokhodD01`. -/
noncomputable def supAbsFunctional (f : SkorokhodD01) : ℝ := sSup (Set.range fun t : I ↦ |f t|)

lemma supAbsFunctional_def (f : SkorokhodD01) :
    supAbsFunctional f = sSup (Set.range fun t : I ↦ |f t|) := rfl

lemma abs_apply_le_supAbsFunctional (f : SkorokhodD01) (t : I) : |f t| ≤ supAbsFunctional f := by
  rcases f.isCadlag.exists_abs_le with ⟨B, hB⟩
  exact le_csSup ⟨B, by rintro _ ⟨s, rfl⟩; exact hB s⟩ ⟨t, rfl⟩

lemma supAbsFunctional_le {f : SkorokhodD01} {c : ℝ} (hc : ∀ t : I, |f t| ≤ c) :
    supAbsFunctional f ≤ c :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hc t)

lemma supAbsFunctional_nonneg (f : SkorokhodD01) : 0 ≤ supAbsFunctional f :=
  (abs_nonneg (f 0)).trans (abs_apply_le_supAbsFunctional f 0)

@[simp]
lemma supAbsFunctional_const (c : ℝ) : supAbsFunctional (SkorokhodD01.const c) = |c| :=
  le_antisymm (supAbsFunctional_le fun _ ↦ le_rfl)
    (abs_apply_le_supAbsFunctional (SkorokhodD01.const c) 0)

@[simp]
lemma supAbsFunctional_zero : supAbsFunctional 0 = 0 :=
  (supAbsFunctional_const 0).trans abs_zero

@[simp]
lemma supAbsFunctional_neg (f : SkorokhodD01) : supAbsFunctional (-f) = supAbsFunctional f := by
  simp only [supAbsFunctional_def, SkorokhodD01.neg_apply, abs_neg]

@[simp]
lemma supAbsFunctional_smul (c : ℝ) (f : SkorokhodD01) :
    supAbsFunctional (c • f) = |c| * supAbsFunctional f := by
  refine le_antisymm (supAbsFunctional_le fun t ↦ ?_) ?_
  · rw [SkorokhodD01.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_supAbsFunctional f t) (abs_nonneg c)
  · rcases eq_or_lt_of_le (abs_nonneg c) with hc0 | hc_pos
    · rw [← hc0, zero_mul]; exact supAbsFunctional_nonneg _
    · rw [← le_div_iff₀' hc_pos]
      refine supAbsFunctional_le fun t ↦ (le_div_iff₀' hc_pos).mpr ?_
      simpa only [SkorokhodD01.smul_apply, smul_eq_mul, abs_mul] using
        abs_apply_le_supAbsFunctional (c • f) t

lemma supAbsFunctional_eq_max (f : SkorokhodD01) :
    supAbsFunctional f = max (supFunctional f) (-infFunctional f) :=
  le_antisymm
    (supAbsFunctional_le fun t ↦ abs_le.mpr
      ⟨by linarith [infFunctional_le f t, le_max_right (supFunctional f) (-infFunctional f)],
        (le_supFunctional f t).trans (le_max_left _ _)⟩)
    (max_le (supFunctional_le fun t ↦ (le_abs_self _).trans (abs_apply_le_supAbsFunctional f t))
      (neg_le.mp (le_infFunctional fun t ↦
        by linarith [(abs_le.mp (abs_apply_le_supAbsFunctional f t)).1])))

/-- The supremum-modulus functional `supAbsFunctional` is 1-Lipschitz for $d_{J_1}$. -/
lemma lipschitzWith_supAbsFunctional : LipschitzWith 1 supAbsFunctional :=
  lipschitzWith_iff_dist_le_mul.mpr fun f g ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, supAbsFunctional_eq_max f,
      supAbsFunctional_eq_max g]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le
      (by simpa [Real.dist_eq] using lipschitzWith_supFunctional.dist_le_mul f g) ?_)
    rw [show -infFunctional f - -infFunctional g = -(infFunctional f - infFunctional g) by ring,
      abs_neg]
    simpa [Real.dist_eq] using lipschitzWith_infFunctional.dist_le_mul f g

/-- The supremum-modulus functional `supAbsFunctional` is continuous for $d_{J_1}$. -/
@[continuity, fun_prop]
lemma continuous_supAbsFunctional : Continuous supAbsFunctional :=
  lipschitzWith_supAbsFunctional.continuous

/-- Exact evaluation of `supAbsFunctional` on `flatRightInterpD01`. -/
lemma supAbsFunctional_flatRightInterpD01 (f : ℕ → ℝ) (n : ℕ) :
    supAbsFunctional (flatRightInterpD01 f n) =
      Finset.sup' (Finset.range (n + 1)) (by simp) (fun k ↦ |f k|) := by
  rw [supAbsFunctional_eq_max, supFunctional_flatRightInterpD01, infFunctional_flatRightInterpD01]
  refine le_antisymm
    (max_le (Finset.sup'_le _ _ fun k hk ↦ (le_abs_self _).trans
        (Finset.le_sup' (fun k ↦ |f k|) hk))
      (neg_le.mp (Finset.le_inf' _ _ fun k hk ↦
        by linarith [(abs_le.mp (Finset.le_sup' (fun k ↦ |f k|) hk)).1])))
    (Finset.sup'_le _ _ fun k hk ↦ abs_le.mpr
      ⟨by linarith [Finset.inf'_le f hk,
            le_max_right (Finset.sup' (Finset.range (n + 1)) (by simp) f)
              (-Finset.inf' (Finset.range (n + 1)) (by simp) f)],
        (Finset.le_sup' f hk).trans (le_max_left _ _)⟩)

/-- The closed strip $\{f \in \mathcal{D}[0, 1] \mid \forall t, a \le f(t) \le b\}$ is closed. -/
lemma isClosed_strip_Icc (a b : ℝ) :
    IsClosed {f : SkorokhodD01 | ∀ t : I, a ≤ f t ∧ f t ≤ b} := by
  rw [show {f : SkorokhodD01 | ∀ t : I, a ≤ f t ∧ f t ≤ b} =
      (infFunctional ⁻¹' Set.Ici a) ∩ (supFunctional ⁻¹' Set.Iic b) by
    ext f; exact ⟨fun h ↦ ⟨le_infFunctional fun t ↦ (h t).1, supFunctional_le fun t ↦ (h t).2⟩,
      fun ⟨ha, hb⟩ t ↦ ⟨ha.trans (infFunctional_le f t), (le_supFunctional f t).trans hb⟩⟩]
  exact (isClosed_Ici.preimage continuous_infFunctional).inter
    (isClosed_Iic.preimage continuous_supFunctional)

/-- The closed strip with right-endpoint constraint $c \le f(1) \le d$ is closed. -/
lemma isClosed_strip_Icc_endpoint (a b c d : ℝ) :
    IsClosed {f : SkorokhodD01 | (∀ t : I, a ≤ f t ∧ f t ≤ b) ∧ c ≤ f 1 ∧ f 1 ≤ d} :=
  (isClosed_strip_Icc a b).inter (isClosed_Icc.preimage continuous_eval_one)

/-- The open strip $\{f \in \mathcal{D}[0, 1] \mid a < \inf_t f(t) \land \sup_t f(t) < b\}$
is open. -/
lemma isOpen_strip_Ioo (a b : ℝ) :
    IsOpen {f : SkorokhodD01 | a < infFunctional f ∧ supFunctional f < b} :=
  (isOpen_Ioi.preimage continuous_infFunctional).inter
    (isOpen_Iio.preimage continuous_supFunctional)

/-- The open strip with right-endpoint constraint $c < f(1) < d$ is open. -/
lemma isOpen_strip_Ioo_endpoint (a b c d : ℝ) :
    IsOpen {f : SkorokhodD01 |
      a < infFunctional f ∧ supFunctional f < b ∧ c < f 1 ∧ f 1 < d} := by
  convert (isOpen_strip_Ioo a b).inter
    ((isOpen_Ioo (a := c) (b := d)).preimage continuous_eval_one) using 1
  ext f; simp [and_assoc]

section StripPortmanteau

variable {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {W : (i : ι) → Ω i → SkorokhodD01} {Y : Ω' → SkorokhodD01} {l : Filter ι}

private lemma limsup_measure_closed_le_of_tendstoInDistribution
    (h : TendstoInDistribution W l Y P P') {F : Set SkorokhodD01} (hF : IsClosed F) :
    l.limsup (fun i ↦ P i (W i ⁻¹' F)) ≤ P' (Y ⁻¹' F) := by
  simpa only [ProbabilityMeasure.coe_mk,
    Measure.map_apply_of_aemeasurable (h.forall_aemeasurable _) hF.measurableSet,
    Measure.map_apply_of_aemeasurable h.aemeasurable_limit hF.measurableSet] using
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hF

private lemma le_liminf_measure_open_of_tendstoInDistribution
    (h : TendstoInDistribution W l Y P P') {U : Set SkorokhodD01} (hU : IsOpen U) :
    P' (Y ⁻¹' U) ≤ l.liminf (fun i ↦ P i (W i ⁻¹' U)) := by
  simpa only [ProbabilityMeasure.coe_mk,
    Measure.map_apply_of_aemeasurable (h.forall_aemeasurable _) hU.measurableSet,
    Measure.map_apply_of_aemeasurable h.aemeasurable_limit hU.measurableSet] using
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hU

/-- Portmanteau upper bound for convergence in distribution in `SkorokhodD01` on a closed strip. -/
theorem limsup_measure_strip_Icc_le_of_tendstoInDistribution
    (h : TendstoInDistribution W l Y P P') (a b : ℝ) :
    l.limsup (fun i ↦ P i {ω | ∀ t : I, a ≤ W i ω t ∧ W i ω t ≤ b}) ≤
      P' {ω | ∀ t : I, a ≤ Y ω t ∧ Y ω t ≤ b} :=
  limsup_measure_closed_le_of_tendstoInDistribution h (isClosed_strip_Icc a b)

/-- Portmanteau upper bound for convergence in distribution on a closed strip with endpoint. -/
theorem limsup_measure_strip_Icc_endpoint_le_of_tendstoInDistribution
    (h : TendstoInDistribution W l Y P P') (a b c d : ℝ) :
    l.limsup (fun i ↦ P i {ω | (∀ t : I, a ≤ W i ω t ∧ W i ω t ≤ b) ∧
        c ≤ W i ω 1 ∧ W i ω 1 ≤ d}) ≤
      P' {ω | (∀ t : I, a ≤ Y ω t ∧ Y ω t ≤ b) ∧ c ≤ Y ω 1 ∧ Y ω 1 ≤ d} :=
  limsup_measure_closed_le_of_tendstoInDistribution h (isClosed_strip_Icc_endpoint a b c d)

/-- Portmanteau lower bound for convergence in distribution in `SkorokhodD01` on an open strip. -/
theorem le_liminf_measure_strip_Ioo_of_tendstoInDistribution
    (h : TendstoInDistribution W l Y P P') (a b : ℝ) :
    P' {ω | a < infFunctional (Y ω) ∧ supFunctional (Y ω) < b} ≤
      l.liminf (fun i ↦ P i {ω | a < infFunctional (W i ω) ∧ supFunctional (W i ω) < b}) :=
  le_liminf_measure_open_of_tendstoInDistribution h (isOpen_strip_Ioo a b)

/-- Portmanteau lower bound for convergence in distribution on an open strip with endpoint. -/
theorem le_liminf_measure_strip_Ioo_endpoint_of_tendstoInDistribution
    (h : TendstoInDistribution W l Y P P') (a b c d : ℝ) :
    P' {ω | a < infFunctional (Y ω) ∧ supFunctional (Y ω) < b ∧ c < Y ω 1 ∧ Y ω 1 < d} ≤
      l.liminf (fun i ↦ P i {ω |
        a < infFunctional (W i ω) ∧ supFunctional (W i ω) < b ∧
          c < W i ω 1 ∧ W i ω 1 < d}) :=
  le_liminf_measure_open_of_tendstoInDistribution h (isOpen_strip_Ioo_endpoint a b c d)

end StripPortmanteau

end StripFunctionals

/-! ### Section 2: Skorokhod Moduli and Arzelà–Ascoli Compactness -/

section ModuliAndCompactness

/-- Billingsley's 3-point modulus of continuity on $\mathcal{D}[0, 1]$:
$w''(f, \delta) = \sup \{ \min(|f(t) - f(t_1)|, |f(t_2) - f(t)|) \mid
t_1 \le t \le t_2,\; t_2 - t_1 \le \delta \}$. -/
noncomputable def skorokhodModulus3 (f : SkorokhodD01) (δ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ t₁ t t₂ : I, t₁ ≤ t ∧ t ≤ t₂ ∧ (t₂ : ℝ) - (t₁ : ℝ) ≤ δ ∧
    r = min |f t - f t₁| |f t₂ - f t|}

lemma skorokhodModulus3_def (f : SkorokhodD01) (δ : ℝ) :
    skorokhodModulus3 f δ =
      sSup {r : ℝ | ∃ t₁ t t₂ : I, t₁ ≤ t ∧ t ≤ t₂ ∧ (t₂ : ℝ) - (t₁ : ℝ) ≤ δ ∧
        r = min |f t - f t₁| |f t₂ - f t|} := rfl

lemma min_abs_sub_le_skorokhodModulus3 (f : SkorokhodD01) {δ : ℝ} {t₁ t t₂ : I}
    (h1 : t₁ ≤ t) (h2 : t ≤ t₂) (hδ : (t₂ : ℝ) - (t₁ : ℝ) ≤ δ) :
    min |f t - f t₁| |f t₂ - f t| ≤ skorokhodModulus3 f δ :=
  le_csSup ⟨2 * supAbsFunctional f, by
    rintro _ ⟨a, b, c, _, _, _, rfl⟩
    linarith [min_le_left |f b - f a| |f c - f b|, abs_sub (f b) (f a),
      abs_apply_le_supAbsFunctional f b, abs_apply_le_supAbsFunctional f a]⟩
    ⟨t₁, t, t₂, h1, h2, hδ, rfl⟩

lemma skorokhodModulus3_nonneg (f : SkorokhodD01) (δ : ℝ) : 0 ≤ skorokhodModulus3 f δ := by
  by_cases hδ : 0 ≤ δ
  · simpa using min_abs_sub_le_skorokhodModulus3 f (t₁ := 0) (t := 0) (t₂ := 0) le_rfl le_rfl
      (by simpa using hδ)
  · rw [skorokhodModulus3_def, show {r : ℝ | ∃ t₁ t t₂ : I, t₁ ≤ t ∧ t ≤ t₂ ∧
        (t₂ : ℝ) - (t₁ : ℝ) ≤ δ ∧ r = min |f t - f t₁| |f t₂ - f t|} = ∅ by
      ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro t₁ t t₂ h1 h2 hle _; linarith [show (t₁ : ℝ) ≤ (t₂ : ℝ) from h1.trans h2],
      Real.sSup_empty]

lemma skorokhodModulus3_le {f : SkorokhodD01} {δ c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t₁ t t₂ : I, t₁ ≤ t → t ≤ t₂ → (t₂ : ℝ) - (t₁ : ℝ) ≤ δ →
      min |f t - f t₁| |f t₂ - f t| ≤ c) :
    skorokhodModulus3 f δ ≤ c :=
  Real.sSup_le (by rintro _ ⟨t₁, t, t₂, h1, h2, hδ, rfl⟩; exact h t₁ t t₂ h1 h2 hδ) hc

lemma skorokhodModulus3_mono (f : SkorokhodD01) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    skorokhodModulus3 f δ₁ ≤ skorokhodModulus3 f δ₂ :=
  skorokhodModulus3_le (skorokhodModulus3_nonneg f δ₂) fun _ _ _ h1 h2 hle ↦
    min_abs_sub_le_skorokhodModulus3 f h1 h2 (hle.trans hδ)

@[simp]
lemma skorokhodModulus3_const (c δ : ℝ) : skorokhodModulus3 (SkorokhodD01.const c) δ = 0 :=
  le_antisymm (skorokhodModulus3_le le_rfl fun _ _ _ _ _ _ ↦ by simp)
    (skorokhodModulus3_nonneg _ δ)

@[simp]
lemma skorokhodModulus3_zero (δ : ℝ) : skorokhodModulus3 0 δ = 0 := skorokhodModulus3_const 0 δ

@[simp]
lemma skorokhodModulus3_neg (f : SkorokhodD01) (δ : ℝ) :
    skorokhodModulus3 (-f) δ = skorokhodModulus3 f δ := by
  simp only [skorokhodModulus3_def, SkorokhodD01.neg_apply]
  congr 1; ext r; simp only [mem_ofPred_eq]
  exact exists_congr fun t₁ ↦ exists_congr fun t ↦ exists_congr fun t₂ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
      rw [show -f t - -f t₁ = -(f t - f t₁) by ring,
        show -f t₂ - -f t = -(f t₂ - f t) by ring, abs_neg, abs_neg]

/-- Billingsley's $\delta$-sparse step-partition modulus on $\mathcal{D}[0, 1]$: for $\delta < 1$,
$w'(f, \delta) = \inf \{ c \ge 0 \mid \exists\text{ }\delta\text{-sparse partition }
0 = t_0 < \dots < t_{k+1} = 1 \text{ with } \mathrm{osc}_{[t_j, t_{j+1})}(f) \le c \}$, and for
$\delta \ge 1$ it saturates at $\mathrm{osc}_{[0, 1)}(f)$ so that $w'(f, \cdot)$ is globally
monotone on $\mathbb{R}$. -/
noncomputable def skorokhodStepModulus (f : SkorokhodD01) (δ : ℝ) : ℝ :=
  if δ < 1 then
    sInf {c : ℝ | 0 ≤ c ∧ ∃ (k : ℕ) (t : Fin (k + 2) → I),
      t 0 = 0 ∧ t (Fin.last (k + 1)) = 1 ∧
      (∀ j : Fin (k + 1), δ < (t j.succ : ℝ) - (t j.castSucc : ℝ)) ∧
      ∀ (j : Fin (k + 1)) (u v : I),
        t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ → |f u - f v| ≤ c}
  else sSup {r : ℝ | ∃ u v : I, u < 1 ∧ v < 1 ∧ r = |f u - f v|}

lemma skorokhodStepModulus_def (f : SkorokhodD01) (δ : ℝ) :
    skorokhodStepModulus f δ =
      if δ < 1 then
        sInf {c : ℝ | 0 ≤ c ∧ ∃ (k : ℕ) (t : Fin (k + 2) → I),
          t 0 = 0 ∧ t (Fin.last (k + 1)) = 1 ∧
          (∀ j : Fin (k + 1), δ < (t j.succ : ℝ) - (t j.castSucc : ℝ)) ∧
          ∀ (j : Fin (k + 1)) (u v : I),
            t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ → |f u - f v| ≤ c}
      else sSup {r : ℝ | ∃ u v : I, u < 1 ∧ v < 1 ∧ r = |f u - f v|} := rfl

private lemma bddAbove_oscIco01 (f : SkorokhodD01) :
    BddAbove {r : ℝ | ∃ u v : I, u < 1 ∧ v < 1 ∧ r = |f u - f v|} :=
  ⟨2 * supAbsFunctional f, by
    rintro _ ⟨u, v, _, _, rfl⟩
    linarith [abs_sub (f u) (f v), abs_apply_le_supAbsFunctional f u,
      abs_apply_le_supAbsFunctional f v]⟩

private lemma skorokhodStepModulusSet_nonempty (f : SkorokhodD01) {δ : ℝ} (hδ : δ < 1) :
    {c : ℝ | 0 ≤ c ∧ ∃ (k : ℕ) (t : Fin (k + 2) → I),
      t 0 = 0 ∧ t (Fin.last (k + 1)) = 1 ∧
      (∀ j : Fin (k + 1), δ < (t j.succ : ℝ) - (t j.castSucc : ℝ)) ∧
      ∀ (j : Fin (k + 1)) (u v : I),
        t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ →
          |f u - f v| ≤ c}.Nonempty :=
  ⟨2 * supAbsFunctional f, by linarith [supAbsFunctional_nonneg f], 0, ![0, 1], rfl, rfl,
    fun j ↦ by fin_cases j; simpa using hδ,
    fun _ u v _ _ _ _ ↦ by
      linarith [abs_sub (f u) (f v), abs_apply_le_supAbsFunctional f u,
        abs_apply_le_supAbsFunctional f v]⟩

lemma skorokhodStepModulus_nonneg (f : SkorokhodD01) (δ : ℝ) : 0 ≤ skorokhodStepModulus f δ := by
  rw [skorokhodStepModulus_def]; split_ifs
  · exact Real.sInf_nonneg fun _ hc ↦ hc.1
  · exact le_csSup (bddAbove_oscIco01 f) ⟨0, 0, by norm_num, by norm_num, by simp⟩

lemma skorokhodStepModulus_le_of_partition {f : SkorokhodD01} {δ c : ℝ} (hc : 0 ≤ c)
    {k : ℕ} {t : Fin (k + 2) → I} (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1)
    (hgap : ∀ j : Fin (k + 1), δ < (t j.succ : ℝ) - (t j.castSucc : ℝ))
    (hosc : ∀ (j : Fin (k + 1)) (u v : I),
      t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ → |f u - f v| ≤ c) :
    skorokhodStepModulus f δ ≤ c := by
  have hδ : δ < 1 := by
    linarith [hgap 0, (t (0 : Fin (k + 1)).succ).2.2, (t (0 : Fin (k + 1)).castSucc).2.1]
  rw [skorokhodStepModulus_def, ite_eq_left hδ]
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hc, k, t, ht0, ht1, hgap, hosc⟩

lemma exists_partition_of_skorokhodStepModulus_lt {f : SkorokhodD01} {δ ε : ℝ}
    (hδ : δ < 1) (h : skorokhodStepModulus f δ < ε) :
    ∃ (k : ℕ) (t : Fin (k + 2) → I),
      t 0 = 0 ∧ t (Fin.last (k + 1)) = 1 ∧
      (∀ j : Fin (k + 1), δ < (t j.succ : ℝ) - (t j.castSucc : ℝ)) ∧
      ∀ (j : Fin (k + 1)) (u v : I),
        t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ → |f u - f v| < ε := by
  rw [skorokhodStepModulus_def, ite_eq_left hδ] at h
  rcases exists_lt_of_csInf_lt (skorokhodStepModulusSet_nonempty f hδ) h with
    ⟨c, ⟨_, k, t, ht0, ht1, hgap, hosc⟩, hcε⟩
  exact ⟨k, t, ht0, ht1, hgap, fun j u v hu1 hu2 hv1 hv2 ↦
    (hosc j u v hu1 hu2 hv1 hv2).trans_lt hcε⟩

lemma skorokhodStepModulus_mono (f : SkorokhodD01) {δ₁ δ₂ : ℝ} (h12 : δ₁ ≤ δ₂) :
    skorokhodStepModulus f δ₁ ≤ skorokhodStepModulus f δ₂ := by
  by_cases hδ₂ : δ₂ < 1
  · have hδ₁ : δ₁ < 1 := h12.trans_lt hδ₂
    simp only [skorokhodStepModulus_def, hδ₁, hδ₂, ↓reduceIte]
    refine csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ (skorokhodStepModulusSet_nonempty f hδ₂) ?_
    rintro c ⟨hc, k, t, ht0, ht1, hgap, hosc⟩
    exact ⟨hc, k, t, ht0, ht1, fun j ↦ h12.trans_lt (hgap j), hosc⟩
  · by_cases hδ₁ : δ₁ < 1
    · rw [show skorokhodStepModulus f δ₂ =
        sSup {r : ℝ | ∃ u v : I, u < 1 ∧ v < 1 ∧ r = |f u - f v|} by
        simp only [skorokhodStepModulus_def, hδ₂, ↓reduceIte]]
      exact skorokhodStepModulus_le_of_partition (k := 0) (t := ![0, 1])
        (le_csSup (bddAbove_oscIco01 f) ⟨0, 0, by norm_num, by norm_num, by simp⟩)
        rfl rfl (fun j ↦ by fin_cases j; simpa using hδ₁)
        (fun j u v _ hu2 _ hv2 ↦ by
          fin_cases j; exact le_csSup (bddAbove_oscIco01 f) ⟨u, v, hu2, hv2, rfl⟩)
    · simp only [skorokhodStepModulus_def, hδ₁, hδ₂, ↓reduceIte, le_rfl]

@[simp]
lemma skorokhodStepModulus_const (c δ : ℝ) : skorokhodStepModulus (SkorokhodD01.const c) δ = 0 := by
  refine le_antisymm ?_ (skorokhodStepModulus_nonneg _ δ)
  by_cases hδ : δ < 1
  · exact skorokhodStepModulus_le_of_partition (k := 0) (t := ![0, 1]) le_rfl rfl rfl
      (fun j ↦ by fin_cases j; simpa using hδ) (fun _ _ _ _ _ _ _ ↦ by simp)
  · rw [skorokhodStepModulus_def, ite_eq_right hδ]
    exact Real.sSup_le (by rintro _ ⟨_, _, _, _, rfl⟩; simp) le_rfl

@[simp]
lemma skorokhodStepModulus_zero (δ : ℝ) : skorokhodStepModulus 0 δ = 0 :=
  skorokhodStepModulus_const 0 δ

@[simp]
lemma skorokhodStepModulus_neg (f : SkorokhodD01) (δ : ℝ) :
    skorokhodStepModulus (-f) δ = skorokhodStepModulus f δ := by
  simp only [skorokhodStepModulus_def, SkorokhodD01.neg_apply]
  have habs : ∀ u v : I, |-f u - -f v| = |f u - f v| := fun u v ↦ by
    rw [show -f u - -f v = -(f u - f v) by ring, abs_neg]
  simp only [habs]

private lemma exists_split_of_skorokhodModulus3 (f : SkorokhodD01) {η M : ℝ}
    (hM : 0 ≤ M) (hw3 : skorokhodModulus3 f η ≤ M) {a b : I} (hab : a ≤ b)
    (hlen : (b : ℝ) - (a : ℝ) ≤ η) :
    ∃ tStar : I, a ≤ tStar ∧ tStar ≤ b ∧
      (∀ u : I, a ≤ u → u < tStar → |f u - f a| ≤ M) ∧
      (∀ u v : I, tStar ≤ u → u ≤ b → tStar ≤ v → v ≤ b → |f u - f v| ≤ 2 * M) := by
  let S : Set ℝ := {x : ℝ | ∃ t : I, a ≤ t ∧ t ≤ b ∧ (t : ℝ) = x ∧ M < |f t - f a|}
  by_cases hS : S.Nonempty
  · have hS_bdd : BddBelow S := ⟨(a : ℝ), by rintro _ ⟨t, hat, _, rfl, _⟩; exact hat⟩
    let xStar : ℝ := sInf S
    have ha_le : (a : ℝ) ≤ xStar := le_csInf hS (by rintro _ ⟨t, hat, _, rfl, _⟩; exact hat)
    have hle_b : xStar ≤ (b : ℝ) := by
      rcases hS with ⟨_, t, _, htb, rfl, _⟩
      exact (csInf_le hS_bdd ⟨t, ‹_›, htb, rfl, ‹_›⟩).trans htb
    let tStar : I := ⟨xStar, a.2.1.trans ha_le, hle_b.trans b.2.2⟩
    have hleft : ∀ u : I, a ≤ u → u < tStar → |f u - f a| ≤ M := fun u hau hut ↦ by
      by_contra! hgt
      exact not_lt_of_ge (csInf_le hS_bdd ⟨u, hau, hut.le.trans hle_b, rfl, hgt⟩) hut
    have huv_le : ∀ p q : I, tStar < p → p ≤ q → q ≤ b → |f p - f q| ≤ 2 * M := by
      intro p q htp hpq hqb
      rcases exists_lt_of_csInf_lt hS (show xStar < (p : ℝ) from htp) with
        ⟨_, ⟨s, has, _, rfl, hsM⟩, hsp⟩
      have hsp' : s ≤ p := le_of_lt (show (s : ℝ) < (p : ℝ) from hsp)
      have hmp := (min_abs_sub_le_skorokhodModulus3 f has hsp'
        (by linarith [show (p : ℝ) ≤ (b : ℝ) from hpq.trans hqb])).trans hw3
      have hmq := (min_abs_sub_le_skorokhodModulus3 f has (hsp'.trans hpq)
        (by linarith [show (q : ℝ) ≤ (b : ℝ) from hqb])).trans hw3
      have hp_le : |f p - f s| ≤ M := by
        rcases min_cases |f s - f a| |f p - f s| with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      have hq_le : |f q - f s| ≤ M := by
        rcases min_cases |f s - f a| |f q - f s| with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      linarith [abs_sub_le (f p) (f s) (f q), abs_sub_comm (f q) (f s)]
    have hright_gt : ∀ u v : I, tStar < u → u ≤ b → tStar < v → v ≤ b → |f u - f v| ≤ 2 * M :=
      fun u v htu hub htv hvb ↦ (le_total u v).elim (fun h ↦ huv_le u v htu h hvb)
        (fun h ↦ abs_sub_comm (f u) (f v) ▸ huv_le v u htv h hub)
    have hstar_v : ∀ v : I, tStar < v → v ≤ b → |f tStar - f v| ≤ 2 * M := fun v htv hvb ↦ by
      have : (𝓝[>] tStar).NeBot := nhdsGT_neBot_of_exists_gt ⟨v, htv⟩
      refine le_of_tendsto (((f.isCadlag.tendsto_nhdsGT (htv.trans_le v.2.2)).sub
        tendsto_const_nhds).abs) ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds htv)] with u h1 h2
      exact hright_gt u v h1 (h2.le.trans hvb) htv hvb
    refine ⟨tStar, ha_le, hle_b, hleft, fun u v htu hub htv hvb ↦ ?_⟩
    rcases eq_or_lt_of_le htu with rfl | htu' <;> rcases eq_or_lt_of_le htv with rfl | htv'
    · simpa using by linarith
    · exact hstar_v v htv' hvb
    · rw [abs_sub_comm]; exact hstar_v u htu' hub
    · exact hright_gt u v htu' hub htv' hvb
  · exact ⟨b, hab, le_rfl, fun u hau hub ↦ by
      by_contra! hgt; exact hS ⟨(u : ℝ), u, hau, hub.le, rfl, hgt⟩,
      fun u v hu1 hu2 hv1 hv2 ↦ by
        rw [le_antisymm hu2 hu1, le_antisymm hv2 hv1]; simpa using hM⟩

private lemma exists_sparse_partition_from (f : SkorokhodD01) {δ M : ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (hM : 0 ≤ M)
    (hw3 : skorokhodModulus3 f (3 * δ) ≤ M)
    (h1 : ∀ s : I, 1 - 4 * δ ≤ (s : ℝ) → s < 1 →
      |f s - f ⟨1 - 4 * δ, by linarith, by linarith⟩| ≤ M) :
    ∀ (n : ℕ) (t₀ r₀ : I),
      1 - (t₀ : ℝ) ≤ (n : ℝ) * δ →
      ((r₀ = 1 ∧ δ < 1 - (t₀ : ℝ)) ∨ (3 / 2 * δ ≤ (r₀ : ℝ) - (t₀ : ℝ))) →
      (∀ u v : I, t₀ ≤ u → u < r₀ → t₀ ≤ v → v < r₀ → |f u - f v| ≤ 2 * M) →
      ∃ (k : ℕ) (t : Fin (k + 2) → I),
        t 0 = t₀ ∧ t (Fin.last (k + 1)) = 1 ∧
        (∀ j : Fin (k + 1), δ < (t j.succ : ℝ) - (t j.castSucc : ℝ)) ∧
        ∀ (j : Fin (k + 1)) (u v : I),
          t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ →
            |f u - f v| ≤ 4 * M := by
  intro n; induction n with
  | zero =>
    intro t₀ r₀ hn hr _; have : 1 ≤ (t₀ : ℝ) := by simpa using hn
    rcases hr with ⟨_, hlt⟩ | hgap <;> linarith [r₀.2.2]
  | succ n ih =>
    intro t₀ r₀ hn hr hosc
    by_cases hdone : r₀ = 1 ∨ 1 - 4 * δ ≤ (t₀ : ℝ)
    · refine ⟨0, ![t₀, 1], rfl, rfl, fun j ↦ by
        fin_cases j; change δ < 1 - (t₀ : ℝ)
        rcases hr with ⟨_, hlt⟩ | hgap <;> linarith [r₀.2.2],
        fun j u v hu1 hu2 hv1 hv2 ↦ ?_⟩
      fin_cases j; rcases hdone with rfl | ht1
      · exact (hosc u v hu1 hu2 hv1 hv2).trans (by linarith)
      · linarith [abs_sub_le (f u) (f ⟨1 - 4 * δ, by linarith, by linarith⟩) (f v),
          abs_sub_comm (f v) (f ⟨1 - 4 * δ, by linarith, by linarith⟩),
          h1 u (ht1.trans hu1) hu2, h1 v (ht1.trans hv1) hv2]
    · push Not at hdone; rcases hdone with ⟨hr_ne1, ht0_lt⟩
      have hr_gap : 3 / 2 * δ ≤ (r₀ : ℝ) - (t₀ : ℝ) := hr.resolve_left fun h ↦ hr_ne1 h.1
      let a : I := ⟨(t₀ : ℝ) + 5 / 4 * δ, by linarith [t₀.2.1], by linarith⟩
      let b : I := ⟨min 1 ((a : ℝ) + 3 * δ), le_min zero_le_one (by linarith [a.2.1]),
        min_le_left _ _⟩
      rcases exists_split_of_skorokhodModulus3 f hM hw3
        (show a ≤ b from le_min a.2.2 (by linarith))
        (by change min 1 ((a : ℝ) + 3 * δ) - (a : ℝ) ≤ 3 * δ
            linarith [min_le_right 1 ((a : ℝ) + 3 * δ)])
        with ⟨tStar, ha_le, _, hleft, hright⟩
      have hstep : ∃ t₁ r₁ : I,
          δ < (t₁ : ℝ) - (t₀ : ℝ) ∧ 1 - (t₁ : ℝ) ≤ (n : ℝ) * δ ∧
          ((r₁ = 1 ∧ δ < 1 - (t₁ : ℝ)) ∨ (3 / 2 * δ ≤ (r₁ : ℝ) - (t₁ : ℝ))) ∧
          (∀ u v : I, t₀ ≤ u → u < t₁ → t₀ ≤ v → v < t₁ → |f u - f v| ≤ 4 * M) ∧
          (∀ u v : I, t₁ ≤ u → u < r₁ → t₁ ≤ v → v < r₁ → |f u - f v| ≤ 2 * M) := by
        have ha_lt_r : a < r₀ := by change (t₀ : ℝ) + 5 / 4 * δ < (r₀ : ℝ); linarith
        by_cases hcase : tStar = 1 ∨ (a : ℝ) + 3 / 2 * δ ≤ (tStar : ℝ)
        · exact ⟨a, tStar, by change δ < ((t₀ : ℝ) + 5 / 4 * δ) - (t₀ : ℝ); linarith,
            by push_cast at hn; change 1 - ((t₀ : ℝ) + 5 / 4 * δ) ≤ _; linarith,
            hcase.elim (fun h ↦ Or.inl ⟨h, by change δ < 1 - ((t₀ : ℝ) + 5 / 4 * δ); linarith⟩)
              (fun h ↦ Or.inr (by linarith)),
            fun u v hu1 hu2 hv1 hv2 ↦
              (hosc u v hu1 (hu2.trans ha_lt_r) hv1 (hv2.trans ha_lt_r)).trans (by linarith),
            fun u v hu1 hu2 hv1 hv2 ↦ by
              linarith [abs_sub_le (f u) (f a) (f v), abs_sub_comm (f v) (f a),
                hleft u hu1 hu2, hleft v hv1 hv2]⟩
        · push Not at hcase; rcases hcase with ⟨_, htStar_lt⟩
          refine ⟨tStar, b,
            by linarith [show (t₀ : ℝ) + 5 / 4 * δ ≤ (tStar : ℝ) from ha_le],
            by push_cast at hn; linarith [show (t₀ : ℝ) + 5 / 4 * δ ≤ (tStar : ℝ) from ha_le],
            ?_, fun u v hu1 hu2 hv1 hv2 ↦ ?_,
            fun u v hu1 hu2 hv1 hv2 ↦ hright u v hu1 hu2.le hv1 hv2.le⟩
          · by_cases hb1 : b = 1
            · exact Or.inl ⟨hb1, by linarith [show (a : ℝ) = (t₀ : ℝ) + 5 / 4 * δ from rfl]⟩
            · have hb_eq : (b : ℝ) = (a : ℝ) + 3 * δ := min_eq_right (le_of_lt (by
                simpa [b] using lt_of_le_of_ne b.2.2 fun h ↦ hb1 (Subtype.ext h)))
              exact Or.inr (by linarith)
          · have ha_ge : t₀ ≤ a := by change (t₀ : ℝ) ≤ (t₀ : ℝ) + 5 / 4 * δ; linarith
            have hbnd : ∀ w : I, t₀ ≤ w → w < tStar → |f w - f a| ≤ 2 * M := fun w hw1 hw2 ↦
              if hwa : w < a then hosc w a hw1 (hwa.trans ha_lt_r) ha_ge ha_lt_r
              else (hleft w (not_lt.mp hwa) hw2).trans (by linarith)
            linarith [abs_sub_le (f u) (f a) (f v), abs_sub_comm (f v) (f a),
              hbnd u hu1 hu2, hbnd v hv1 hv2]
      rcases hstep with ⟨t₁, r₁, hgap0, hn₁, hr₁, hosc0, hosc1⟩
      rcases ih t₁ r₁ hn₁ hr₁ hosc1 with ⟨k', t', ht'0, ht'1, hgap', hosc'⟩
      refine ⟨k' + 1, Fin.cons t₀ t', rfl, by rw [← Fin.succ_last, Fin.cons_succ]; exact ht'1,
        fun j ↦ Fin.cases (by simpa [ht'0] using hgap0) (fun i ↦ by simpa using hgap' i) j,
        fun j ↦ Fin.cases (fun u v hu1 hu2 hv1 hv2 ↦ by
            simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one,
              Fin.cons_one, ht'0] at hu1 hu2 hv1 hv2; exact hosc0 u v hu1 hu2 hv1 hv2)
          (fun i u v hu1 hu2 hv1 hv2 ↦ by
            rw [← Fin.succ_castSucc, Fin.cons_succ] at hu1 hv1; rw [Fin.cons_succ] at hu2 hv2
            exact hosc' i u v hu1 hu2 hv1 hv2) j⟩

/-- **Billingsley's modulus comparison**: for $0 < \delta < 1/4$ and $M \ge 0$, if
$w''(f, 3\delta) \le M$ and the boundary oscillations on $[0, 2\delta)$ and $[1 - 4\delta, 1)$
are at most $M$, then $w'(f, \delta) \le 4 M$. -/
theorem skorokhodStepModulus_le_of_skorokhodModulus3 (f : SkorokhodD01) {δ M : ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (hM : 0 ≤ M)
    (hw3 : skorokhodModulus3 f (3 * δ) ≤ M)
    (h0 : ∀ s : I, (s : ℝ) < 2 * δ → |f s - f 0| ≤ M)
    (h1 : ∀ s : I, 1 - 4 * δ ≤ (s : ℝ) → s < 1 →
      |f s - f ⟨1 - 4 * δ, by linarith, by linarith⟩| ≤ M) :
    skorokhodStepModulus f δ ≤ 4 * M := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  rcases exists_sparse_partition_from f hδ0 hδ4 hM hw3 h1 n 0 ⟨2 * δ, by linarith, by linarith⟩
    (by have := (div_lt_iff₀ hδ0).mp hn; change 1 - 0 ≤ (n : ℝ) * δ; linarith)
    (Or.inr (by change 3 / 2 * δ ≤ 2 * δ - 0; linarith))
    (fun u v _ hu2 _ hv2 ↦ by
      linarith [abs_sub_le (f u) (f 0) (f v), abs_sub_comm (f v) (f 0), h0 u hu2, h0 v hv2]) with
    ⟨k, t, ht0, ht1, hgap, hosc⟩
  exact skorokhodStepModulus_le_of_partition (by linarith) ht0 ht1 hgap hosc

private lemma skorokhodStepModulus_le_of_j1_perturb {f g : SkorokhodD01} {δ' c η : ℝ}
    (hc : 0 ≤ c) (hη : 0 < η) (hfg : dist f g < η) {k : ℕ} {t : Fin (k + 2) → I}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1)
    (hgap : ∀ j : Fin (k + 1), δ' + 2 * η ≤ (t j.succ : ℝ) - (t j.castSucc : ℝ))
    (hosc : ∀ (j : Fin (k + 1)) (u v : I),
      t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ → |f u - f v| ≤ c) :
    skorokhodStepModulus g δ' ≤ c + 2 * η := by
  rw [SkorokhodD01.dist_eq] at hfg
  rcases exists_timeChange01_skorokhodJ1Cost_lt hfg with ⟨lam, hlam⟩
  let s : Fin (k + 2) → I := fun i ↦ lam⁻¹ (t i)
  refine skorokhodStepModulus_le_of_partition (k := k) (t := s) (by linarith)
    (by simp [s, ht0]) (by simp [s, ht1]) (fun j ↦ ?_) (fun j u v hu1 hu2 hv1 hv2 ↦ ?_)
  · have hdt : ∀ i, |(s i : ℝ) - (t i : ℝ)| < η := fun i ↦
      ((abs_sub_le_timeChangeDist lam⁻¹ (t i)).trans_eq (timeChangeDist_inv lam)).trans_lt
        ((timeChangeDist_le_skorokhodJ1Cost f g lam).trans_lt hlam)
    linarith [(abs_lt.mp (hdt j.castSucc)).2, (abs_lt.mp (hdt j.succ)).1, hgap j]
  · linarith [abs_sub_le (g u) (f (lam u)) (g v), abs_sub_le (f (lam u)) (f (lam v)) (g v),
      abs_sub_comm (g u) (f (lam u)),
      (abs_apply_sub_le_skorokhodJ1Cost f g lam u).trans_lt hlam,
      (abs_apply_sub_le_skorokhodJ1Cost f g lam v).trans_lt hlam,
      hosc j (lam u) (lam v) (by simpa [s] using lam.monotone hu1)
        (by simpa [s] using lam.strictMono hu2) (by simpa [s] using lam.monotone hv1)
        (by simpa [s] using lam.strictMono hv2)]

/-- Stability of `skorokhodStepModulus` under $J_1$ perturbations. -/
lemma skorokhodStepModulus_le_of_dist_lt {f g : SkorokhodD01} {δ η : ℝ}
    (hη0 : 0 < η) (hηδ : η < δ / 4) (hδ1 : δ < 1) (hfg : dist f g < η) :
    skorokhodStepModulus g (δ / 2) ≤ skorokhodStepModulus f δ + 2 * η := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases exists_partition_of_skorokhodStepModulus_lt hδ1
    (lt_add_of_pos_right (skorokhodStepModulus f δ) hε) with ⟨k, t, ht0, ht1, hgap, hosc⟩
  exact (skorokhodStepModulus_le_of_j1_perturb (by linarith [skorokhodStepModulus_nonneg f δ]) hη0
    hfg ht0 ht1 (fun j ↦ by linarith [hgap j])
    (fun j u v hu1 hu2 hv1 hv2 ↦ (hosc j u v hu1 hu2 hv1 hv2).le)).trans_eq (by ring)

/-- For $\delta < 1$ and $\varepsilon \in \mathbb{R}$, the sublevel set
$\{f \in \mathcal{D}[0, 1] \mid w'(f, \delta) < \varepsilon\}$ is open in $d_{J_1}$. -/
lemma isOpen_skorokhodStepModulus_lt {δ : ℝ} (hδ1 : δ < 1) (ε : ℝ) :
    IsOpen {f : SkorokhodD01 | skorokhodStepModulus f δ < ε} := by
  rw [Metric.isOpen_iff]; intro f hf
  rw [mem_ofPred_eq, skorokhodStepModulus_def, ite_eq_left hδ1] at hf
  rcases exists_lt_of_csInf_lt (skorokhodStepModulusSet_nonempty f hδ1) hf with
    ⟨c, ⟨hc0, k, t, ht0, ht1, hgap, hosc⟩, hcε⟩
  let gfn : Fin (k + 1) → ℝ := fun j ↦ (t j.succ : ℝ) - (t j.castSucc : ℝ)
  let gap : ℝ := Finset.univ.inf' Finset.univ_nonempty gfn
  have hδ_lt_gap : δ < gap := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hgap j
  let η : ℝ := min ((gap - δ) / 3) ((ε - c) / 3)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  refine ⟨η, hη, fun g hgf ↦ (skorokhodStepModulus_le_of_j1_perturb hc0 hη
    (dist_comm g f ▸ Metric.mem_ball.mp hgf) ht0 ht1 (fun j ↦ by
      have hgj : gap ≤ gfn j := Finset.inf'_le gfn (Finset.mem_univ j)
      linarith [min_le_left ((gap - δ) / 3) ((ε - c) / 3)]) hosc).trans_lt
    (by linarith [min_le_right ((gap - δ) / 3) ((ε - c) / 3)])⟩

/-- For $\delta < 1$ and $\varepsilon \in \mathbb{R}$, the superlevel set
$\{f \in \mathcal{D}[0, 1] \mid \varepsilon \le w'(f, \delta)\}$ is closed in $d_{J_1}$. -/
lemma isClosed_skorokhodStepModulus_ge {δ : ℝ} (hδ1 : δ < 1) (ε : ℝ) :
    IsClosed {f : SkorokhodD01 | ε ≤ skorokhodStepModulus f δ} := by
  convert (isOpen_skorokhodStepModulus_lt hδ1 ε).isClosed_compl using 1
  ext f; simp [not_lt]

/-! #### Compact step-function and piecewise-linear helpers for Arzelà–Ascoli -/

private noncomputable def partIdx {k : ℕ} (s : Fin (k + 2) → ℝ) (x : ℝ) : Fin (k + 2) := by
  classical
  exact if h : (Finset.univ.filter fun i ↦ s i ≤ x).Nonempty then
    (Finset.univ.filter fun i ↦ s i ≤ x).max' h else 0

private lemma partIdx_eq_of_mem_Ico {k : ℕ} {s : Fin (k + 2) → ℝ} (hs : StrictMono s)
    (j : Fin (k + 1)) {x : ℝ} (hx1 : s j.castSucc ≤ x) (hx2 : x < s j.succ) :
    partIdx s x = j.castSucc := by
  dsimp only [partIdx]; split_ifs with h
  · refine le_antisymm (Finset.max'_le _ h j.castSucc fun i hi ↦ ?_)
      (Finset.le_max' _ j.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩))
    by_contra! hgt
    exact not_le.mpr hx2 ((hs.monotone (Fin.le_iff_val_le_val.mpr
      (Nat.succ_le_of_lt hgt))).trans (Finset.mem_filter.mp hi).2)
  · exact absurd ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩⟩ h

private lemma exists_mem_Ico_of_part {k : ℕ} {s : Fin (k + 2) → ℝ}
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∃ j : Fin (k + 1), s j.castSucc ≤ x ∧ x < s j.succ := by
  classical
  let S := Finset.univ.filter fun i : Fin (k + 2) ↦ s i ≤ x
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
  let m := S.max' hne
  have hm_le : s m ≤ x := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
  have hm_lt : m < Fin.last (k + 1) := by
    by_contra! hge; rw [le_antisymm (Fin.le_last m) hge, hs1] at hm_le; linarith
  let j : Fin (k + 1) := ⟨m.1, hm_lt⟩; have hcs : j.castSucc = m := Fin.ext rfl
  refine ⟨j, hcs.symm ▸ hm_le, ?_⟩; by_contra! hle
  exact not_lt_of_ge (Finset.le_max' S j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
    (show m < j.succ from hcs ▸ j.castSucc_lt_succ)

private lemma partIdx_one {k : ℕ} {s : Fin (k + 2) → ℝ} (hs1 : s (Fin.last (k + 1)) = 1) :
    partIdx s 1 = Fin.last (k + 1) := by
  dsimp only [partIdx]; split_ifs with h
  · exact le_antisymm (Fin.le_last _) (Finset.le_max' _ (Fin.last (k + 1))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1.le⟩))
  · exact absurd ⟨Fin.last (k + 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1.le⟩⟩ h

private noncomputable def realStepFun {k : ℕ} {s : Fin (k + 2) → ℝ}
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) (hs : StrictMono s)
    (y : Fin (k + 2) → ℝ) : SkorokhodD01 :=
  ⟨fun t ↦ y (partIdx s t.1), by
    classical
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rcases exists_mem_Ico_of_part hs0 hs1 t.2.1 ht with ⟨j, hj1, hj2⟩
      dsimp only; rw [partIdx_eq_of_mem_Ico hs j hj1 hj2]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((isOpen_lt continuous_subtype_val continuous_const).mem_nhds hj2)]
        with u hu1 hu2
      rw [partIdx_eq_of_mem_Ico hs j (hj1.trans (show (t : ℝ) < (u : ℝ) from hu1).le) hu2]
    · let S := Finset.univ.filter fun i : Fin (k + 2) ↦ s i < (t : ℝ)
      have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hs0]⟩⟩
      let m := S.max' hne
      have hm_lt_t : s m < (t : ℝ) := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
      have hm_lt_last : m < Fin.last (k + 1) := by
        by_contra! hge; rw [le_antisymm (Fin.le_last m) hge, hs1] at hm_lt_t; linarith [t.2.2]
      let j : Fin (k + 1) := ⟨m.1, hm_lt_last⟩; have hcs : j.castSucc = m := Fin.ext rfl
      have ht_le_succ : (t : ℝ) ≤ s j.succ := by
        by_contra! hlt
        exact not_lt_of_ge (Finset.le_max' S j.succ
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
          (show m < j.succ from hcs ▸ j.castSucc_lt_succ)
      refine ⟨y j.castSucc, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((isOpen_lt continuous_const continuous_subtype_val).mem_nhds (hcs.symm ▸ hm_lt_t))]
        with u h1 h2
      rw [partIdx_eq_of_mem_Ico hs j h2.le
        ((show (u : ℝ) < (t : ℝ) from h1).trans_le ht_le_succ)]⟩

private noncomputable def pwLinVal {k : ℕ} (t s : Fin (k + 2) → ℝ) (x : ℝ) : ℝ :=
  if h : (partIdx t x).1 < k + 1 then
    let j : Fin (k + 1) := ⟨(partIdx t x).1, h⟩
    s j.castSucc + (s j.succ - s j.castSucc) / (t j.succ - t j.castSucc) * (x - t j.castSucc)
  else 1

private lemma pwLinVal_eq_on_Ico {k : ℕ} {t s : Fin (k + 2) → ℝ} (ht : StrictMono t)
    (j : Fin (k + 1)) {x : ℝ} (hx1 : t j.castSucc ≤ x) (hx2 : x < t j.succ) :
    pwLinVal t s x = s j.castSucc +
      (s j.succ - s j.castSucc) / (t j.succ - t j.castSucc) * (x - t j.castSucc) := by
  simp only [pwLinVal, partIdx_eq_of_mem_Ico ht j hx1 hx2, Fin.val_castSucc, j.isLt,
    ↓reduceDIte, Fin.eta]

private lemma pwLinVal_maps_Ico {k : ℕ} {t s : Fin (k + 2) → ℝ} (ht : StrictMono t)
    (hs : StrictMono s) (j : Fin (k + 1)) {x : ℝ} (hx1 : t j.castSucc ≤ x) (hx2 : x < t j.succ) :
    s j.castSucc ≤ pwLinVal t s x ∧ pwLinVal t s x < s j.succ := by
  rw [pwLinVal_eq_on_Ico ht j hx1 hx2]
  have hd : 0 < t j.succ - t j.castSucc := sub_pos.mpr (ht j.castSucc_lt_succ)
  have hs_pos : 0 < s j.succ - s j.castSucc := sub_pos.mpr (hs j.castSucc_lt_succ)
  refine ⟨by linarith [mul_nonneg (div_nonneg hs_pos.le hd.le) (sub_nonneg.mpr hx1)], ?_⟩
  have hmul := mul_lt_mul_of_pos_left (sub_lt_sub_right hx2 (t j.castSucc)) (div_pos hs_pos hd)
  rw [div_mul_cancel₀ _ hd.ne'] at hmul; linarith

private lemma monotoneOn_pwLinVal {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    (hs1 : s (Fin.last (k + 1)) = 1) (hs : StrictMono s) : MonotoneOn (pwLinVal t s) I := by
  intro x hx y hy hxy
  have hone : pwLinVal t s 1 = 1 := by simp [pwLinVal, partIdx_one ht1]
  rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
  · rw [hone]; rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
    · rw [hone]
    · rcases exists_mem_Ico_of_part ht0 ht1 hx.1 hx_lt with ⟨j, hj1, hj2⟩
      exact (pwLinVal_maps_Ico ht hs j hj1 hj2).2.le.trans (hs1 ▸ hs.monotone (Fin.le_last j.succ))
  · rcases exists_mem_Ico_of_part ht0 ht1 hx.1 (hxy.trans_lt hy_lt) with ⟨j₁, h1, h2⟩
    rcases exists_mem_Ico_of_part ht0 ht1 hy.1 hy_lt with ⟨j₂, h3, h4⟩
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact (pwLinVal_maps_Ico ht hs j₁ h1 h2).2.le.trans
        ((hs.monotone (Fin.succ_le_castSucc_iff.mpr hlt)).trans
          (pwLinVal_maps_Ico ht hs j₂ h3 h4).1)
    · rw [pwLinVal_eq_on_Ico ht j₁ h1 h2, pwLinVal_eq_on_Ico ht j₁ h3 h4]; gcongr
      exact div_nonneg (sub_nonneg.mpr (hs.monotone (Fin.castSucc_le_succ j₁)))
        (sub_nonneg.mpr (ht.monotone (Fin.castSucc_le_succ j₁)))
    · linarith [ht.monotone (Fin.succ_le_castSucc_iff.mpr hgt)]

private lemma pwLinVal_sub_self_abs_le {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    {ε : ℝ} (h_close : ∀ i : Fin (k + 2), |s i - t i| ≤ ε) {x : ℝ} (hx : x ∈ I) :
    |pwLinVal t s x - x| ≤ ε := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · simp only [pwLinVal, partIdx_one ht1, Fin.val_last, lt_self_iff_false, ↓reduceDIte, sub_self,
      abs_zero]; exact (abs_nonneg _).trans (h_close 0)
  · rcases exists_mem_Ico_of_part ht0 ht1 hx.1 hx_lt with ⟨j, hj1, hj2⟩
    rw [pwLinVal_eq_on_Ico ht j hj1 hj2]
    let α : ℝ := (x - t j.castSucc) / (t j.succ - t j.castSucc)
    have hd : 0 < t j.succ - t j.castSucc := sub_pos.mpr (ht j.castSucc_lt_succ)
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hj1) hd.le
    have hα1 : α ≤ 1 := (div_le_one hd).mpr (sub_le_sub_right hj2.le _)
    have hid : s j.castSucc + (s j.succ - s j.castSucc) / (t j.succ - t j.castSucc) *
        (x - t j.castSucc) - x =
        (1 - α) * (s j.castSucc - t j.castSucc) + α * (s j.succ - t j.succ) := by
      dsimp only [α]; have hne := hd.ne'; field_simp [hne]; ring
    rw [hid]
    calc |(1 - α) * (s j.castSucc - t j.castSucc) + α * (s j.succ - t j.succ)|
        ≤ (1 - α) * |s j.castSucc - t j.castSucc| + α * |s j.succ - t j.succ| :=
          (abs_add_le _ _).trans_eq (by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg hα0])
      _ ≤ (1 - α) * ε + α * ε := add_le_add
          (mul_le_mul_of_nonneg_left (h_close j.castSucc) (sub_nonneg.mpr hα1))
          (mul_le_mul_of_nonneg_left (h_close j.succ) hα0)
      _ = ε := by ring

private noncomputable def pwLinTimeChange01 {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) (hs : StrictMono s) : TimeChange01 := by
  have hmem : ∀ {a b : Fin (k + 2) → ℝ}, a 0 = 0 → a (Fin.last (k + 1)) = 1 → StrictMono a →
      b 0 = 0 → b (Fin.last (k + 1)) = 1 → StrictMono b → ∀ x : I, pwLinVal a b x.1 ∈ I :=
    fun {a b} ha0 ha1 ha hb0 hb1 hb x ↦ by
      have h0 : pwLinVal a b 0 = 0 := by
        rw [pwLinVal_eq_on_Ico ha 0 ha0.le (ha0 ▸ ha (0 : Fin (k + 1)).castSucc_lt_succ)]
        simp only [Fin.castSucc_zero, ha0, hb0, sub_self, mul_zero, add_zero]
      exact ⟨h0.symm.trans_le (monotoneOn_pwLinVal ha0 ha1 ha hb1 hb
        ⟨le_rfl, zero_le_one⟩ x.2 x.2.1),
        (monotoneOn_pwLinVal ha0 ha1 ha hb1 hb x.2 ⟨zero_le_one, le_rfl⟩ x.2.2).trans_eq
          (by simp [pwLinVal, partIdx_one ha1])⟩
  have hinv : ∀ {a b : Fin (k + 2) → ℝ}, a 0 = 0 → a (Fin.last (k + 1)) = 1 → StrictMono a →
      b (Fin.last (k + 1)) = 1 → StrictMono b → ∀ x ∈ I, pwLinVal b a (pwLinVal a b x) = x :=
    fun {a b} ha0 ha1 ha hb1 hb x hx ↦ by
      rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
      · simp [pwLinVal, partIdx_one ha1, partIdx_one hb1]
      · rcases exists_mem_Ico_of_part ha0 ha1 hx.1 hx_lt with ⟨j, hj1, hj2⟩
        have hm := pwLinVal_maps_Ico ha hb j hj1 hj2
        rw [pwLinVal_eq_on_Ico hb j hm.1 hm.2, pwLinVal_eq_on_Ico ha j hj1 hj2]
        have han : a j.succ - a j.castSucc ≠ 0 := sub_ne_zero.mpr (ha j.castSucc_lt_succ).ne'
        have hbn : b j.succ - b j.castSucc ≠ 0 := sub_ne_zero.mpr (hb j.castSucc_lt_succ).ne'
        field_simp [han, hbn]; ring
  let f : I → I := fun x ↦ ⟨pwLinVal t s x.1, hmem ht0 ht1 ht hs0 hs1 hs x⟩
  let g : I → I := fun y ↦ ⟨pwLinVal s t y.1, hmem hs0 hs1 hs ht0 ht1 ht y⟩
  have hfg : ∀ x, g (f x) = x := fun x ↦ Subtype.ext (hinv ht0 ht1 ht hs1 hs x.1 x.2)
  let e : I ≃o I :=
    { toFun := f, invFun := g, left_inv := hfg,
      right_inv := fun y ↦ Subtype.ext (hinv hs0 hs1 hs ht1 ht y.1 y.2)
      map_rel_iff' := fun {x y} ↦
        ⟨fun h ↦ Subtype.coe_le_coe.mp (by
            have hle := monotoneOn_pwLinVal hs0 hs1 hs ht1 ht (f x).2 (f y).2 h
            have hx : pwLinVal s t (f x).1 = x.1 := congrArg Subtype.val (hfg x)
            have hy : pwLinVal s t (f y).1 = y.1 := congrArg Subtype.val (hfg y)
            rw [hx, hy] at hle; exact hle),
          fun h ↦ monotoneOn_pwLinVal ht0 ht1 ht hs1 hs x.2 y.2 h⟩ }
  exact ⟨e.toHomeomorph, e.strictMono⟩

private lemma isCadlagOnIcc_of_uniform_pow_half {g : ℕ → SkorokhodD01} {f : I → ℝ}
    (h : ∀ m : ℕ, ∀ t : I, |f t - g m t| ≤ (1 / 2 : ℝ) ^ m) : IsCadlagOnIcc f := by
  have hpow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨fun t ht ↦ Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨m, hm⟩ := (hpow.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3))).exists
    rcases Metric.tendsto_nhdsWithin_nhds.mp ((g m).isCadlag.tendsto_nhdsGT ht)
        (ε / 3) (by linarith) with ⟨δ, hδ, hgm⟩
    refine ⟨δ, hδ, fun s hts hdist ↦ ?_⟩
    rw [Real.dist_eq]
    have h3 : |g m s - g m t| < ε / 3 := by simpa [Real.dist_eq] using hgm hts hdist
    linarith [abs_sub_le (f s) (g m s) (f t), abs_sub_le (g m s) (g m t) (f t),
      abs_sub_comm (f t) (g m t), h m s, h m t]
  · choose L hL using fun m ↦ (g m).isCadlag.exists_tendsto_nhdsLT ht
    obtain ⟨Lstar, hLstar⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := (hpow.eventually (Iio_mem_nhds
        (by linarith : 0 < ε / 2))).exists_forall_of_atTop
      refine ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
      have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
      have hle : |L m₁ - L m₂| ≤ (1 / 2 : ℝ) ^ m₁ + (1 / 2 : ℝ) ^ m₂ :=
        le_of_tendsto (((hL m₁).sub (hL m₂)).abs) (Eventually.of_forall fun s ↦ by
          linarith [abs_sub_le (g m₁ s) (f s) (g m₂ s), abs_sub_comm (g m₁ s) (f s),
            h m₁ s, h m₂ s])
      rw [Real.dist_eq]; linarith [hN m₁ hm₁, hN m₂ hm₂])
    refine ⟨Lstar, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨m, hm1, hm2⟩ := ((hpow.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3))).and
      (hLstar.eventually (Metric.ball_mem_nhds Lstar (by linarith : 0 < ε / 3)))).exists
    rcases Metric.tendsto_nhdsWithin_nhds.mp (hL m) (ε / 3) (by linarith) with ⟨δ, hδ, hgm⟩
    refine ⟨δ, hδ, fun s hst hdist ↦ ?_⟩
    rw [Real.dist_eq]
    have h2 : |g m s - L m| < ε / 3 := by simpa [Real.dist_eq] using hgm hst hdist
    have h3 : |L m - Lstar| < ε / 3 := by simpa [Metric.mem_ball, Real.dist_eq] using hm2
    linarith [abs_sub_le (f s) (g m s) Lstar, abs_sub_le (g m s) (L m) Lstar, h m s]

private lemma exists_subseq_diag {P : ℕ → (ℕ → ℕ) → Prop}
    (hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ → ∃ θ : ℕ → ℕ, StrictMono θ ∧ P m (ψ ∘ θ))
    (hsub : ∀ (m : ℕ) (ψ ρ : ℕ → ℕ), StrictMono ρ → P m ψ → P m (ψ ∘ ρ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, P m (fun n ↦ φ (m + 1 + n)) := by
  classical
  let seq : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := Nat.rec ⟨id, strictMono_id⟩ fun m ⟨ψ, hψ⟩ ↦
    ⟨ψ ∘ (hstep m ψ hψ).choose, hψ.comp (hstep m ψ hψ).choose_spec.1⟩
  have hcomp : ∀ m k : ℕ, ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (seq (m + k)).1 = (seq m).1 ∘ ρ := by
    intro m k; induction k with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ k ih =>
      rcases ih with ⟨ρ, hρ, heq⟩
      let θ := (hstep (m + k) (seq (m + k)).1 (seq (m + k)).2).choose
      exact ⟨ρ ∘ θ, hρ.comp (hstep (m + k) (seq (m + k)).1 (seq (m + k)).2).choose_spec.1,
        by change (seq (m + k)).1 ∘ θ = (seq m).1 ∘ (ρ ∘ θ); rw [heq]; rfl⟩
  let φ : ℕ → ℕ := fun n ↦ (seq n).1 n
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    (seq n).2 (lt_of_le_of_lt ((hstep n (seq n).1 (seq n).2).choose_spec.1.id_le n)
      ((hstep n (seq n).1 (seq n).2).choose_spec.1 (Nat.lt_succ_self n)))
  refine ⟨φ, hφ_mono, fun m ↦ ?_⟩
  let tailIdx : ℕ → ℕ := fun n ↦ (hcomp (m + 1) n).choose (m + 1 + n)
  have htail_eq : (fun n ↦ φ (m + 1 + n)) = (seq (m + 1)).1 ∘ tailIdx :=
    funext fun n ↦ congrFun (hcomp (m + 1) n).choose_spec.2 (m + 1 + n)
  rw [htail_eq]
  refine hsub m (seq (m + 1)).1 tailIdx (fun a b hab ↦ ?_)
    (hstep m (seq m).1 (seq m).2).choose_spec.2
  have hlt : φ (m + 1 + a) < φ (m + 1 + b) := hφ_mono (by omega)
  rw [congrFun htail_eq a, congrFun htail_eq b] at hlt
  exact (seq (m + 1)).2.lt_iff_lt.mp hlt

private lemma nat_lt_of_partition_gap {k : ℕ} {t : Fin (k + 2) → I} {δ : ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1)
    (hgap : ∀ j : Fin (k + 1), δ < (t j.succ : ℝ) - (t j.castSucc : ℝ)) :
    (k + 1 : ℝ) * δ < 1 := by
  let g : ℕ → ℝ := fun i ↦ if hi : i < k + 2 then (t ⟨i, hi⟩ : ℝ) else 0
  have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j (_ : j ∈ Finset.univ) ↦
    hgap j
  have htel : ∑ j : Fin (k + 1), ((t j.succ : ℝ) - (t j.castSucc : ℝ)) = 1 := by
    have hcongr : ∑ j : Fin (k + 1), ((t j.succ : ℝ) - (t j.castSucc : ℝ)) =
        ∑ j : Fin (k + 1), (g (j.1 + 1) - g j.1) :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [g]
        rw [dite_eq_left (show j.1 + 1 < k + 2 from j.succ.isLt),
          dite_eq_left (show j.1 < k + 2 from j.castSucc.isLt)]
        rfl
    rw [hcongr, Fin.sum_univ_eq_sum_range (fun i ↦ g (i + 1) - g i), Finset.sum_range_sub g (k + 1)]
    simp only [g, Nat.lt_succ_self, Nat.zero_lt_succ, ↓reduceDIte]
    change (t (Fin.last (k + 1)) : ℝ) - (t 0 : ℝ) = 1; simp [ht0, ht1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, htel] at hsum_lt
  simpa using hsum_lt

/-- **Arzelà–Ascoli compactness criterion in $\mathcal{D}[0, 1]$**: any closed subset
$K \subseteq \mathcal{D}[0, 1]$ with uniformly bounded supremum modulus and uniformly vanishing
step-partition modulus $w'(f, \delta) \to 0$ is compact in the Skorokhod $J_1$ topology. -/
theorem isCompact_of_supAbs_le_and_stepModulus {K : Set SkorokhodD01} (hK_closed : IsClosed K)
    {M : ℝ} (hM : ∀ f ∈ K, supAbsFunctional f ≤ M)
    (hmod : ∀ ε > 0, ∃ δ > 0, ∀ f ∈ K, skorokhodStepModulus f δ < ε) :
    IsCompact K := by
  classical
  rw [isCompact_iff_isSeqCompact]; intro fn hfn
  have hδ_ex : ∀ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      ∀ f ∈ K, skorokhodStepModulus f δ < (1 / 2 : ℝ) ^ (m + 1) := fun m ↦ by
    rcases hmod ((1 / 2 : ℝ) ^ (m + 1)) (by positivity) with ⟨δ₀, hδ₀, hδ₀_lt⟩
    exact ⟨min δ₀ (1 / 4), lt_min hδ₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
      fun f hf ↦ (skorokhodStepModulus_mono f (min_le_left _ _)).trans_lt (hδ₀_lt f hf)⟩
  choose δ hδ_pos hδ_lt hδ_mod using hδ_ex
  let P : ℕ → (ℕ → ℕ) → Prop := fun m ψ ↦
    ∃ (k : ℕ) (s y : Fin (k + 2) → ℝ) (t : ℕ → Fin (k + 2) → I),
      s 0 = 0 ∧ s (Fin.last (k + 1)) = 1 ∧ (∀ j : Fin (k + 1), δ m ≤ s j.succ - s j.castSucc) ∧
      (∀ n, t n 0 = 0 ∧ t n (Fin.last (k + 1)) = 1 ∧
        (∀ j : Fin (k + 1), δ m < (t n j.succ : ℝ) - (t n j.castSucc : ℝ)) ∧
        ∀ (j : Fin (k + 1)) (u v : I), t n j.castSucc ≤ u → u < t n j.succ →
          t n j.castSucc ≤ v → v < t n j.succ →
            |fn (ψ n) u - fn (ψ n) v| < (1 / 2 : ℝ) ^ (m + 1)) ∧
      (∀ i, Tendsto (fun n ↦ (t n i : ℝ)) atTop (𝓝 (s i))) ∧
      (∀ i, Tendsto (fun n ↦ fn (ψ n) (t n i)) atTop (𝓝 (y i)))
  have hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ → ∃ θ : ℕ → ℕ, StrictMono θ ∧ P m (ψ ∘ θ) := by
    intro m ψ _
    choose kn tn htn0 htn1 htn_gap htn_osc using fun n ↦
      exists_partition_of_skorokhodStepModulus_lt ((hδ_lt m).trans (by norm_num))
        (hδ_mod m (fn (ψ n)) (hfn (ψ n)))
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ m)
    have hkn_lt : ∀ n, kn n < N := fun n ↦ by
      have h1 := (lt_div_iff₀ (hδ_pos m)).mpr
        (nat_lt_of_partition_gap (htn0 n) (htn1 n) (htn_gap n))
      exact_mod_cast (by linarith : (kn n : ℝ) < (N : ℝ))
    obtain ⟨k₀, hk₀_inf⟩ := Finite.exists_infinite_fiber (fun n ↦ (⟨kn n, hkn_lt n⟩ : Fin N))
    obtain ⟨θ₁, hθ₁_mono, hθ₁_eq⟩ := Filter.extraction_of_frequently_atTop
      (Filter.frequently_atTop.mpr fun a ↦ by
        obtain ⟨b, hb_mem, hb_gt⟩ := (Set.infinite_coe_iff.mp hk₀_inf).exists_gt a
        exact ⟨b, hb_gt.le, congrArg Fin.val (Set.mem_singleton_iff.mp hb_mem)⟩)
    let k : ℕ := k₀.1; have hθ₁_eq' : ∀ n, k = kn (θ₁ n) := fun n ↦ (hθ₁_eq n).symm
    let t₁ : ℕ → Fin (k + 2) → I := fun n i ↦ tn (θ₁ n) (Fin.cast (by rw [hθ₁_eq' n]) i)
    obtain ⟨⟨s, y⟩, _, θ₂, hθ₂_mono, hθ₂_tend⟩ :=
      ((isCompact_univ_pi fun _ : Fin (k + 2) ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
        (isCompact_univ_pi fun _ : Fin (k + 2) ↦ isCompact_Icc (a := -M) (b := M))).tendsto_subseq
      (x := fun n ↦ (fun i ↦ (t₁ n i : ℝ), fun i ↦ fn (ψ (θ₁ n)) (t₁ n i)))
      (fun n ↦ ⟨fun i _ ↦ (t₁ n i).2, fun i _ ↦
        abs_le.mp ((abs_apply_le_supAbsFunctional _ _).trans (hM _ (hfn _)))⟩)
    have hs_tend := tendsto_pi_nhds.mp ((continuous_fst.tendsto _).comp hθ₂_tend)
    have hy_tend := tendsto_pi_nhds.mp ((continuous_snd.tendsto _).comp hθ₂_tend)
    have ht₁_prop : ∀ n, t₁ n 0 = 0 ∧ t₁ n (Fin.last (k + 1)) = 1 ∧
        (∀ j : Fin (k + 1), δ m < (t₁ n j.succ : ℝ) - (t₁ n j.castSucc : ℝ)) ∧
        ∀ (j : Fin (k + 1)) (u v : I), t₁ n j.castSucc ≤ u → u < t₁ n j.succ →
          t₁ n j.castSucc ≤ v → v < t₁ n j.succ →
            |fn (ψ (θ₁ n)) u - fn (ψ (θ₁ n)) v| < (1 / 2 : ℝ) ^ (m + 1) := fun n ↦
      ⟨htn0 (θ₁ n), by simpa [t₁, Fin.cast_last] using htn1 (θ₁ n),
        fun j ↦ htn_gap (θ₁ n) (Fin.cast (by rw [hθ₁_eq' n]) j),
        fun j u v hu1 hu2 hv1 hv2 ↦
          htn_osc (θ₁ n) (Fin.cast (by rw [hθ₁_eq' n]) j) u v hu1 hu2 hv1 hv2⟩
    refine ⟨θ₁ ∘ θ₂, hθ₁_mono.comp hθ₂_mono, k, s, y, fun n ↦ t₁ (θ₂ n),
      tendsto_nhds_unique (hs_tend 0) (by simp [fun n ↦ (ht₁_prop (θ₂ n)).1]),
      tendsto_nhds_unique (hs_tend (Fin.last (k + 1))) (by simp [fun n ↦ (ht₁_prop (θ₂ n)).2.1]),
      fun j ↦ ge_of_tendsto ((hs_tend j.succ).sub (hs_tend j.castSucc))
        (Eventually.of_forall fun n ↦ ((ht₁_prop (θ₂ n)).2.2.1 j).le),
      fun n ↦ ht₁_prop (θ₂ n), hs_tend, hy_tend⟩
  obtain ⟨φ, hφ_mono, hφ_P⟩ := exists_subseq_diag hstep
    (by rintro m ψ ρ hρ ⟨k, s, y, t, hs0, hs1, hsgap, htprop, hstend, hytend⟩
        exact ⟨k, s, y, fun n ↦ t (ρ n), hs0, hs1, hsgap, fun n ↦ htprop (ρ n),
          fun i ↦ (hstend i).comp hρ.tendsto_atTop, fun i ↦ (hytend i).comp hρ.tendsto_atTop⟩)
  choose km sm ym tm hsm0 hsm1 hsm_gap htm_prop htm_tend hym_tend using hφ_P
  have hsm_mono : ∀ m, StrictMono (sm m) := fun m ↦
    Fin.strictMono_iff_lt_succ.mpr fun j ↦ by linarith [hsm_gap m j, hδ_pos m]
  let gm : ℕ → SkorokhodD01 := fun m ↦ realStepFun (hsm0 m) (hsm1 m) (hsm_mono m) (ym m)
  have hym1_eq : ∀ m, ym m (Fin.last (km m + 1)) = ym 0 (Fin.last (km 0 + 1)) := fun m ↦ by
    have hfn1 : ∀ r, Tendsto (fun n ↦ fn (φ (r + 1 + n)) 1) atTop
        (𝓝 (ym r (Fin.last (km r + 1)))) := fun r ↦ by
      simpa only [fun n ↦ (htm_prop r n).2.1] using hym_tend r (Fin.last (km r + 1))
    exact tendsto_nhds_unique (hfn1 m) (((hfn1 0).comp (tendsto_add_atTop_nat m)).congr fun n ↦ by
      change fn (φ (0 + 1 + (n + m))) 1 = fn (φ (m + 1 + n)) 1
      rw [show 0 + 1 + (n + m) = m + 1 + n by omega])
  have hgm_cauchy : ∀ m₁ m₂ : ℕ, ∀ t : I,
      |gm m₁ t - gm m₂ t| ≤ (1 / 2 : ℝ) ^ m₁ + (1 / 2 : ℝ) ^ m₂ := by
    intro m₁ m₂ t; rcases eq_or_lt_of_le t.2.2 with ht1 | ht_lt
    · rw [show t = 1 from Subtype.ext ht1]
      change |ym m₁ (partIdx (sm m₁) 1) - ym m₂ (partIdx (sm m₂) 1)| ≤ _
      rw [partIdx_one (hsm1 m₁), partIdx_one (hsm1 m₂), hym1_eq m₁, hym1_eq m₂, sub_self, abs_zero]
      positivity
    · rcases exists_mem_Ico_of_part (hsm0 m₁) (hsm1 m₁) t.2.1 ht_lt with ⟨j₁, hj₁1, hj₁2⟩
      rcases exists_mem_Ico_of_part (hsm0 m₂) (hsm1 m₂) t.2.1 ht_lt with ⟨j₂, hj₂1, hj₂2⟩
      let b : ℝ := min (sm m₁ j₁.succ) (sm m₂ j₂.succ)
      have htb : (t : ℝ) < b := lt_min hj₁2 hj₂2
      let u : I := ⟨((t : ℝ) + b) / 2, by linarith [t.2.1], by
        linarith [min_le_left (sm m₁ j₁.succ) (sm m₂ j₂.succ),
          hsm1 m₁ ▸ (hsm_mono m₁).monotone (Fin.le_last j₁.succ)]⟩
      have hEv (r s : ℕ) (j : Fin (km r + 1)) (h1 : sm r j.castSucc < (u : ℝ))
          (h2 : (u : ℝ) < sm r j.succ) :
          ∀ᶠ n in atTop, |fn (φ (r + 1 + (n + s))) u - ym r j.castSucc| < (1 / 2 : ℝ) ^ r := by
        filter_upwards [((htm_tend r j.castSucc).comp (tendsto_add_atTop_nat s)).eventually
          (Iio_mem_nhds h1), ((htm_tend r j.succ).comp (tendsto_add_atTop_nat s)).eventually
          (Ioi_mem_nhds h2), ((hym_tend r j.castSucc).comp (tendsto_add_atTop_nat s)).eventually
          (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (r + 1)))]
          with n hlt1 hlt2 hball
        have hosc := (htm_prop r (n + s)).2.2.2 j u (tm r (n + s) j.castSucc) (le_of_lt hlt1) hlt2
          le_rfl (Subtype.coe_lt_coe.mp (by linarith [(htm_prop r (n + s)).2.2.1 j, hδ_pos r]))
        simp only [Function.comp_apply, Real.dist_eq] at hball
        linarith [abs_sub_le (fn (φ (r + 1 + (n + s))) u)
          (fn (φ (r + 1 + (n + s))) (tm r (n + s) j.castSucc)) (ym r j.castSucc),
          show (1 / 2 : ℝ) ^ (r + 1) + (1 / 2 : ℝ) ^ (r + 1) = (1 / 2 : ℝ) ^ r by ring]
      obtain ⟨n, h1, h2⟩ := ((hEv m₁ m₂ j₁
        (by change sm m₁ j₁.castSucc < ((t : ℝ) + b) / 2; linarith)
        (by change ((t : ℝ) + b) / 2 < sm m₁ j₁.succ
            linarith [min_le_left (sm m₁ j₁.succ) (sm m₂ j₂.succ)])).and
        (hEv m₂ m₁ j₂ (by change sm m₂ j₂.castSucc < ((t : ℝ) + b) / 2; linarith)
        (by change ((t : ℝ) + b) / 2 < sm m₂ j₂.succ
            linarith [min_le_right (sm m₁ j₁.succ) (sm m₂ j₂.succ)]))).exists
      rw [show m₁ + 1 + (n + m₂) = m₂ + 1 + (n + m₁) by omega] at h1
      change |ym m₁ (partIdx (sm m₁) t.1) - ym m₂ (partIdx (sm m₂) t.1)| ≤ _
      rw [partIdx_eq_of_mem_Ico (hsm_mono m₁) j₁ hj₁1 hj₁2,
        partIdx_eq_of_mem_Ico (hsm_mono m₂) j₂ hj₂1 hj₂2]
      linarith [abs_sub_le (ym m₁ j₁.castSucc) (fn (φ (m₂ + 1 + (n + m₁))) u) (ym m₂ j₂.castSucc),
        abs_sub_comm (ym m₁ j₁.castSucc) (fn (φ (m₂ + 1 + (n + m₁))) u)]
  have hpow0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose ffun hffun using fun t : I ↦ cauchySeq_tendsto_of_complete
    (Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := (hpow0.eventually (Iio_mem_nhds
        (by linarith : 0 < ε / 2))).exists_forall_of_atTop
      exact ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ by
        rw [Real.dist_eq]; linarith [hgm_cauchy m₁ m₂ t, hN m₁ hm₁, hN m₂ hm₂]⟩)
  have hf_unif : ∀ m : ℕ, ∀ t : I, |ffun t - gm m t| ≤ (1 / 2 : ℝ) ^ m := fun m t ↦
    le_of_tendsto_of_tendsto ((hffun t).sub tendsto_const_nhds).abs
      (by simpa only [add_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ) ^ m)).add hpow0)
      (Eventually.of_forall fun m₂ ↦ by dsimp only; rw [abs_sub_comm]; exact hgm_cauchy m m₂ t)
  let f : SkorokhodD01 := ⟨ffun, isCadlagOnIcc_of_uniform_pow_half hf_unif⟩
  have hfn_tend : Tendsto (fn ∘ φ) atTop (𝓝 f) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨m, hm⟩ := (hpow0.eventually (Iio_mem_nhds (by linarith : 0 < ε / 2))).exists
    have hgm_f : dist (gm m) f ≤ (1 / 2 : ℝ) ^ m :=
      dist_le_sup_abs (gm m) f (by positivity) fun t ↦ by rw [abs_sub_comm]; exact hf_unif m t
    obtain ⟨N, hN⟩ := ((eventually_all.mpr fun i ↦ ((htm_tend m i).eventually
      (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ m))).mono fun n hn ↦ by
        simpa only [Metric.mem_ball, Real.dist_eq] using hn.le).and
      (eventually_all.mpr fun i ↦ ((hym_tend m i).eventually (Metric.ball_mem_nhds _
        (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1)))).mono fun n hn ↦ by
          simpa only [Metric.mem_ball, Real.dist_eq] using hn.le)).exists_forall_of_atTop
    refine ⟨m + 1 + N, fun n hn ↦ ?_⟩
    let p : ℕ := n - (m + 1); have hnp : m + 1 + p = n := by omega
    rcases hN p (by omega) with ⟨htp, hyp⟩
    have htm_mono : StrictMono (fun i ↦ (tm m p i : ℝ)) :=
      Fin.strictMono_iff_lt_succ.mpr fun j ↦ by linarith [(htm_prop m p).2.2.1 j, hδ_pos m]
    let lam : TimeChange01 := pwLinTimeChange01 (hsm0 m) (hsm1 m) (hsm_mono m)
      (congrArg Subtype.val (htm_prop m p).1) (congrArg Subtype.val (htm_prop m p).2.1) htm_mono
    have hdist_g : dist (fn (φ n)) (gm m) ≤ (1 / 2 : ℝ) ^ m := by
      rw [← hnp, SkorokhodD01.dist_eq]
      refine (skorokhodJ1Dist_le_cost (fn (φ (m + 1 + p))) (gm m) lam).trans (skorokhodJ1Cost_le
        (fun s ↦ pwLinVal_sub_self_abs_le (hsm0 m) (hsm1 m) (hsm_mono m) htp s.2) fun s ↦ ?_)
      rcases eq_or_lt_of_le s.2.2 with hs1 | hs_lt
      · rw [show s = 1 from Subtype.ext hs1, lam.map_one]
        change |fn (φ (m + 1 + p)) 1 - ym m (partIdx (sm m) 1)| ≤ _
        rw [partIdx_one (hsm1 m), ← (htm_prop m p).2.1]
        linarith [hyp (Fin.last (km m + 1)), show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) by positivity,
          show (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m by ring]
      · rcases exists_mem_Ico_of_part (hsm0 m) (hsm1 m) s.2.1 hs_lt with ⟨j, hj1, hj2⟩
        have hmaps := pwLinVal_maps_Ico (hsm_mono m) htm_mono j hj1 hj2
        change |fn (φ (m + 1 + p)) (lam s) - ym m (partIdx (sm m) s.1)| ≤ _
        rw [partIdx_eq_of_mem_Ico (hsm_mono m) j hj1 hj2]
        have hosc := (htm_prop m p).2.2.2 j (lam s) (tm m p j.castSucc)
          hmaps.1 hmaps.2 le_rfl (htm_mono j.castSucc_lt_succ)
        dsimp only at hosc
        linarith [abs_sub_le (fn (φ (m + 1 + p)) (lam s)) (fn (φ (m + 1 + p)) (tm m p j.castSucc))
          (ym m j.castSucc), hyp j.castSucc,
          show (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m by ring]
    exact (dist_triangle (fn (φ n)) (gm m) f).trans_lt (by linarith)
  exact ⟨f, hK_closed.mem_of_tendsto hfn_tend (Eventually.of_forall fun n ↦ hfn (φ n)),
    φ, hφ_mono, hfn_tend⟩

/-- **Tightness criterion in $\mathcal{D}[0, 1]$ from uniform modulus control**: a family
$S \subseteq \mathrm{Measure}\;\mathcal{D}[0, 1]$ is tight if `supAbsFunctional` is uniformly
tight and `skorokhodStepModulus` vanishes uniformly in measure as $\delta \downarrow 0$. -/
theorem isTightMeasureSet_skorokhodD01_of_modulus {S : Set (Measure SkorokhodD01)}
    (hsup : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 ≤ M ∧
      ∀ μ ∈ S, μ {f : SkorokhodD01 | M < supAbsFunctional f} ≤ η)
    (hmod : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ μ ∈ S, μ {f : SkorokhodD01 | ε ≤ skorokhodStepModulus f δ} ≤ η) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro η hη
  by_cases hη_top : η = ⊤
  · subst hη_top; exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  rcases hsup (η / 2) (ENNReal.div_pos hη.ne' ENNReal.ofNat_ne_top) with ⟨M, _, hM_le⟩
  choose δ hδ_pos hδ_lt1 hδ_le using fun k : ℕ ↦
    hmod ((1 / 2 : ℝ) ^ (k + 1)) (by positivity) (η / (2 : ℝ≥0∞) ^ (k + 2))
      (ENNReal.div_pos hη.ne' (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
  let A : Set SkorokhodD01 := {f | supAbsFunctional f ≤ M} ∩
    ⋂ k : ℕ, {f | skorokhodStepModulus f (δ k) < (1 / 2 : ℝ) ^ (k + 1)}
  let K : Set SkorokhodD01 := closure A
  have hK_mod : ∀ ε > 0, ∃ δ' > 0, ∀ g ∈ K, skorokhodStepModulus g δ' < ε := fun ε hε ↦ by
    obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)).eventually
      (Iio_mem_nhds (by linarith : 0 < ε / 2))).exists
    simp only [Function.comp_apply] at hk
    refine ⟨δ k / 2, half_pos (hδ_pos k), fun g hg ↦ ?_⟩
    have hr : 0 < min (δ k / 8) (ε / 8) := lt_min (by linarith [hδ_pos k]) (by linarith)
    rcases Metric.mem_closure_iff.mp hg _ hr with ⟨f, hfA, hgf⟩
    have hstep := skorokhodStepModulus_le_of_dist_lt hr ((min_le_left _ _).trans_lt
      (by linarith [hδ_pos k])) (hδ_lt1 k) (dist_comm g f ▸ hgf)
    have hf_lt : skorokhodStepModulus f (δ k) < (1 / 2 : ℝ) ^ (k + 1) := mem_iInter.mp hfA.2 k
    linarith [min_le_right (δ k / 8) (ε / 8)]
  refine ⟨K, isCompact_of_supAbs_le_and_stepModulus isClosed_closure (fun g hg ↦
    closure_minimal inter_subset_left
      (isClosed_Iic.preimage continuous_supAbsFunctional) hg) hK_mod,
    fun μ hμ ↦ ?_⟩
  have hsub : Kᶜ ⊆ {f | M < supAbsFunctional f} ∪
      ⋃ k : ℕ, {f | (1 / 2 : ℝ) ^ (k + 1) ≤ skorokhodStepModulus f (δ k)} := fun f hf ↦ by
    have hfA : f ∉ A := fun h ↦ hf (subset_closure h)
    simp only [A, mem_inter_iff, mem_ofPred_eq, mem_iInter, not_and_or, not_le, not_forall,
      not_lt] at hfA
    exact hfA.elim Or.inl fun ⟨k, hk⟩ ↦ Or.inr (mem_iUnion.mpr ⟨k, hk⟩)
  have htsum : ∑' k : ℕ, η / (2 : ℝ≥0∞) ^ (k + 2) = η / 2 := by
    simp_rw [show ∀ k : ℕ, η / (2 : ℝ≥0∞) ^ (k + 2) = (η / 4) * ((2 : ℝ≥0∞)⁻¹) ^ k from fun k ↦ by
      rw [div_eq_mul_inv, pow_add, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)),
        show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num, ENNReal.inv_pow, ← mul_assoc, mul_right_comm,
        ← div_eq_mul_inv], ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
      show (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ by rw [← ENNReal.one_sub_inv_two]; simp,
      inv_inv, div_eq_mul_inv, mul_assoc]
    congr 1; rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  calc μ Kᶜ ≤ μ {f | M < supAbsFunctional f} +
        ∑' k : ℕ, μ {f | (1 / 2 : ℝ) ^ (k + 1) ≤ skorokhodStepModulus f (δ k)} :=
        ((measure_mono hsub).trans (measure_union_le _ _)).trans
          (add_le_add le_rfl (measure_iUnion_le _))
    _ ≤ η / 2 + ∑' k : ℕ, η / (2 : ℝ≥0∞) ^ (k + 2) :=
        add_le_add (hM_le μ hμ) (tsum_le_tsum fun k ↦ hδ_le k μ hμ)
    _ = η := by rw [htsum, ENNReal.add_halves]

end ModuliAndCompactness

end ProbabilityTheory
