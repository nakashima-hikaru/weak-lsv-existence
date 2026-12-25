module

public import PaperLib.Probability.SkorokhodSpace.Compactness
public import PaperLib.Probability.SkorokhodSpace.IntervalUniform
public import Mathlib.Probability.Process.Stopping

/-!
# Bounded Stopping Times and Aldous' Dyadic Modulus Bound on $\mathcal{D}[0, 1]$

Develops finite-range bounded stopping times on subintervals
(`ProbabilityTheory.IsFiniteStoppingTimeOn`), canonical natural filtrations on $\mathcal{D}[0, 1]$
(`ProbabilityTheory.naturalFiltrationD01`) and $D([0, T], \mathbb{R})$
(`ProbabilityTheory.naturalFiltrationIcc`), Aldous' two-scale dyadic step-modulus tail estimate
(`measureReal_skorokhodStepModulus_le_of_aldous_two_scale`), and Aldous' tightness criterion on
$\mathcal{D}[0, 1]$ (Billingsley, *Convergence of Probability Measures*, 1999, Theorem 16.10;
Aldous, *Ann. Probab.* **6** (1978), 335–340).

To avoid right-continuity hypotheses on filtrations or continuous-time optional stopping, the core
tightness theorem (`isTightMeasureSet_skorokhodD01_of_aldous_finite`) requires the increment tail
bound only on finitely-valued stopping times $\tau : \Omega_i \to [0, 1]$ and deterministic lags
$0 \le \theta \le \delta$. General bounded stopping-time and natural-filtration forms follow
immediately.

## Main declarations

- **Bounded stopping times and natural filtrations**:
  `ProbabilityTheory.IsFiniteStoppingTimeOn`, `ProbabilityTheory.isFiniteStoppingTimeOn_def`,
  `ProbabilityTheory.isFiniteStoppingTimeOn_iff`, `ProbabilityTheory.isStoppingTime_coe`,
  `ProbabilityTheory.isFiniteStoppingTimeOn_const`,
  `ProbabilityTheory.isFiniteStoppingTimeOn_min_add_const`,
  `ProbabilityTheory.naturalFiltrationD01`, `ProbabilityTheory.naturalFiltrationD01_def`,
  `ProbabilityTheory.naturalFiltrationD01_apply`, `ProbabilityTheory.adapted_naturalFiltrationD01`,
  `ProbabilityTheory.naturalFiltrationIcc`, `ProbabilityTheory.naturalFiltrationIcc_def`,
  `ProbabilityTheory.naturalFiltrationIcc_apply`, `ProbabilityTheory.adapted_naturalFiltrationIcc`.
- **Two-scale dyadic modulus bound and Aldous tightness on $\mathcal{D}[0, 1]$**:
  `ProbabilityTheory.measureReal_skorokhodStepModulus_le_of_aldous_two_scale`,
  `ProbabilityTheory.isTightMeasureSet_skorokhodD01_of_aldous_finite`,
  `ProbabilityTheory.isTightMeasureSet_skorokhodD01_of_aldous`,
  `ProbabilityTheory.isTightMeasureSet_skorokhodD01_of_aldous_natural`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace ProbabilityTheory

/-! ### Part 1: Bounded Finite-Range Stopping Times and Natural Filtrations -/

section StoppingTimes

/-- A bounded finite-range stopping time taking values in a preordered index type `J` (such as
`[0, 1]` or `[0, T]`): `(range τ).Finite` and `{ω | τ ω ≤ t}` is `ℱ t`-measurable for every
`t : J`. -/
def IsFiniteStoppingTimeOn {Ω J : Type*} [Preorder J] {m : MeasurableSpace Ω}
    (ℱ : Filtration J m) (τ : Ω → J) : Prop :=
  (Set.range τ).Finite ∧ IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop J))

lemma isFiniteStoppingTimeOn_def {Ω J : Type*} [Preorder J] {m : MeasurableSpace Ω}
    (ℱ : Filtration J m) (τ : Ω → J) :
    IsFiniteStoppingTimeOn ℱ τ =
      ((Set.range τ).Finite ∧ IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop J))) := rfl

@[simp, grind =]
lemma isFiniteStoppingTimeOn_iff {Ω J : Type*} [Preorder J] {m : MeasurableSpace Ω}
    {ℱ : Filtration J m} {τ : Ω → J} :
    IsFiniteStoppingTimeOn ℱ τ ↔
      (Set.range τ).Finite ∧ IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop J)) := Iff.rfl

lemma IsFiniteStoppingTimeOn.finite_range {Ω J : Type*} [Preorder J] {m : MeasurableSpace Ω}
    {ℱ : Filtration J m} {τ : Ω → J} (hτ : IsFiniteStoppingTimeOn ℱ τ) :
    (Set.range τ).Finite := hτ.1

lemma IsFiniteStoppingTimeOn.isStoppingTime {Ω J : Type*} [Preorder J] {m : MeasurableSpace Ω}
    {ℱ : Filtration J m} {τ : Ω → J} (hτ : IsFiniteStoppingTimeOn ℱ τ) :
    IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop J)) := hτ.2

lemma IsFiniteStoppingTimeOn.measurableSet_le {Ω J : Type*} [Preorder J] {m : MeasurableSpace Ω}
    {ℱ : Filtration J m} {τ : Ω → J} (hτ : IsFiniteStoppingTimeOn ℱ τ) (t : J) :
    MeasurableSet[ℱ t] {ω | τ ω ≤ t} := by
  simpa using hτ.2 t

/-- Coercing a `J`-valued map `τ` into `WithTop J` yields an `ℱ`-stopping time whenever every
sublevel set `{ω | τ ω ≤ t}` is `ℱ t`-measurable. -/
lemma isStoppingTime_coe {Ω J : Type*} [Preorder J] {m : MeasurableSpace Ω}
    {ℱ : Filtration J m} {τ : Ω → J} (h : ∀ t : J, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) :
    IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop J)) := fun t ↦ by simpa using h t

/-- Every constant time $c \in J$ defines a finite-range stopping time. -/
lemma isFiniteStoppingTimeOn_const {Ω J : Type*} [Preorder J] {m : MeasurableSpace Ω}
    (ℱ : Filtration J m) (c : J) : IsFiniteStoppingTimeOn ℱ (fun _ : Ω ↦ c) :=
  ⟨(Set.finite_singleton c).subset (by rintro _ ⟨_, rfl⟩; rfl), isStoppingTime_const ℱ c⟩

/-- Clamping a shifted finite-range stopping time $\omega \mapsto \min(T, \tau(\omega) + c)$ on
$[0, T]$ ($c \ge 0$, $0 \le T$) yields a finite-range stopping time. -/
lemma isFiniteStoppingTimeOn_min_add_const {Ω : Type*} {m : MeasurableSpace Ω} {T : ℝ}
    (hT : 0 ≤ T) (ℱ : Filtration (Icc (0 : ℝ) T) m) {τ : Ω → Icc (0 : ℝ) T}
    (hτ : IsFiniteStoppingTimeOn ℱ τ) {c : ℝ} (hc : 0 ≤ c) :
    IsFiniteStoppingTimeOn ℱ (fun ω ↦
      ⟨min T ((τ ω : ℝ) + c), le_min hT (by linarith [(τ ω).2.1]), min_le_left _ _⟩) := by
  let τ' : Ω → Icc (0 : ℝ) T := fun ω ↦
    ⟨min T ((τ ω : ℝ) + c), le_min hT (by linarith [(τ ω).2.1]), min_le_left _ _⟩
  refine ⟨(hτ.finite_range.image fun s : Icc (0 : ℝ) T ↦
    (⟨min T ((s : ℝ) + c), le_min hT (by linarith [s.2.1]), min_le_left _ _⟩ :
      Icc (0 : ℝ) T)).subset ?_, isStoppingTime_coe fun t ↦ ?_⟩
  · rintro _ ⟨ω, rfl⟩; exact ⟨τ ω, ⟨ω, rfl⟩, rfl⟩
  rcases le_or_gt T (t : ℝ) with hTt | htT
  · rw [show {ω : Ω | τ' ω ≤ t} = Set.univ by
      ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]; exact (min_le_left _ _).trans hTt]
    exact MeasurableSet.univ
  · rcases lt_or_ge (t : ℝ) c with htc | hct
    · rw [show {ω : Ω | τ' ω ≤ t} = ∅ by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        change ¬ min T ((τ ω : ℝ) + c) ≤ (t : ℝ); intro hle
        rcases min_cases T ((τ ω : ℝ) + c) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [(τ ω).2.1]]
      exact @MeasurableSet.empty _ (ℱ t)
    · let s : Icc (0 : ℝ) T := ⟨(t : ℝ) - c, sub_nonneg.mpr hct, by linarith [t.2.2]⟩
      have hst : s ≤ t := by change (t : ℝ) - c ≤ (t : ℝ); linarith
      rw [show {ω : Ω | τ' ω ≤ t} = {ω : Ω | τ ω ≤ s} by
        ext ω; simp only [mem_ofPred_eq]
        change min T ((τ ω : ℝ) + c) ≤ (t : ℝ) ↔ (τ ω : ℝ) ≤ (t : ℝ) - c; rw [min_le_iff]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ False.elim (not_lt.mpr h1 htT)) (fun h2 ↦ by linarith),
          fun h ↦ Or.inr (by linarith)⟩]
      exact ℱ.mono hst _ (hτ.measurableSet_le s)

/-- The canonical filtration generated by a càdlàg process `X : Ω → SkorokhodD01`. -/
def naturalFiltrationD01 {Ω : Type*} {mΩ : MeasurableSpace Ω} (X : Ω → SkorokhodD01)
    (hX : Measurable X) : Filtration I mΩ :=
  Filtration.natural (fun t ω ↦ X ω t) fun t ↦
    ((SkorokhodD01.measurable_eval t).comp hX).stronglyMeasurable

lemma naturalFiltrationD01_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (X : Ω → SkorokhodD01)
    (hX : Measurable X) :
    naturalFiltrationD01 X hX =
      Filtration.natural (fun t ω ↦ X ω t) fun t ↦
        ((SkorokhodD01.measurable_eval t).comp hX).stronglyMeasurable := rfl

@[simp, grind =]
lemma naturalFiltrationD01_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (X : Ω → SkorokhodD01)
    (hX : Measurable X) (t : I) :
    naturalFiltrationD01 X hX t =
      ⨆ s ≤ t, MeasurableSpace.comap (fun ω ↦ X ω s) inferInstance := rfl

/-- Every measurable càdlàg process `X : Ω → SkorokhodD01` is adapted to its natural filtration. -/
lemma adapted_naturalFiltrationD01 {Ω : Type*} {_m : MeasurableSpace Ω} (X : Ω → SkorokhodD01)
    (hX : Measurable X) (t : I) :
    Measurable[naturalFiltrationD01 X hX t] (fun ω ↦ X ω t) := by
  intro A hA
  exact le_iSup₂ (f := fun s (_ : s ≤ t) ↦
    MeasurableSpace.comap (fun ω ↦ X ω s) inferInstance) t le_rfl _ ⟨A, hA, rfl⟩

/-- The canonical filtration generated by a càdlàg process `X : Ω → SkorokhodIcc T ℝ`. -/
def naturalFiltrationIcc {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
    (X : Ω → SkorokhodIcc T ℝ) (hX : Measurable X) : Filtration (Icc (0 : ℝ) T) mΩ :=
  Filtration.natural (fun t ω ↦ X ω t) fun t ↦
    ((SkorokhodIcc.measurable_eval t).comp hX).stronglyMeasurable

lemma naturalFiltrationIcc_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
    (X : Ω → SkorokhodIcc T ℝ) (hX : Measurable X) :
    naturalFiltrationIcc X hX =
      Filtration.natural (fun t ω ↦ X ω t) fun t ↦
        ((SkorokhodIcc.measurable_eval t).comp hX).stronglyMeasurable := rfl

@[simp, grind =]
lemma naturalFiltrationIcc_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
    (X : Ω → SkorokhodIcc T ℝ) (hX : Measurable X) (t : Icc (0 : ℝ) T) :
    naturalFiltrationIcc X hX t =
      ⨆ s ≤ t, MeasurableSpace.comap (fun ω ↦ X ω s) inferInstance := rfl

/-- Every measurable càdlàg process `X : Ω → SkorokhodIcc T ℝ` is adapted to its natural
filtration. -/
lemma adapted_naturalFiltrationIcc {Ω : Type*} {_m : MeasurableSpace Ω} {T : ℝ}
    (X : Ω → SkorokhodIcc T ℝ) (hX : Measurable X) (t : Icc (0 : ℝ) T) :
    Measurable[naturalFiltrationIcc X hX t] (fun ω ↦ X ω t) := by
  intro A hA
  exact le_iSup₂ (f := fun s (_ : s ≤ t) ↦
    MeasurableSpace.comap (fun ω ↦ X ω s) inferInstance) t le_rfl _ ⟨A, hA, rfl⟩

end StoppingTimes

/-! ### Part 2: Dyadic Hitting Times and Aldous' Criterion on $\mathcal{D}[0, 1]$ -/

section AldousD01

private noncomputable def dyadicPt (m k : ℕ) : I :=
  ⟨min 1 ((k : ℝ) / (2 : ℝ) ^ m), le_min zero_le_one (by positivity), min_le_left _ _⟩

private lemma dyadicPt_val_of_le {m k : ℕ} (hk : k ≤ 2 ^ m) :
    (dyadicPt m k : ℝ) = (k : ℝ) / (2 : ℝ) ^ m := by
  have hle : (k : ℝ) / (2 : ℝ) ^ m ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hk
  exact min_eq_right hle

private lemma dyadicPt_two_pow (m : ℕ) : dyadicPt m (2 ^ m) = 1 :=
  Subtype.ext (by simp [dyadicPt_val_of_le le_rfl])

private lemma dyadicPt_zero (m : ℕ) : dyadicPt m 0 = 0 :=
  Subtype.ext (by simp [dyadicPt])

private lemma dyadicPt_strictMono {m a b : ℕ} (hab : a < b) (hb : b ≤ 2 ^ m) :
    dyadicPt m a < dyadicPt m b := by
  change (dyadicPt m a : ℝ) < (dyadicPt m b : ℝ)
  rw [dyadicPt_val_of_le (hab.le.trans hb), dyadicPt_val_of_le hb]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by positivity)

private lemma dyadicPt_mono {m a b : ℕ} (hab : a ≤ b) : dyadicPt m a ≤ dyadicPt m b := by
  change (dyadicPt m a : ℝ) ≤ (dyadicPt m b : ℝ)
  exact min_le_min_left 1 (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity))

private noncomputable def hitNextIdx (m : ℕ) (η : ℝ) (f : SkorokhodD01) (a : ℕ) : ℕ := by
  classical
  let S : Finset ℕ := (Finset.Ioc a (2 ^ m)).filter fun r ↦
    η ≤ |f (dyadicPt m r) - f (dyadicPt m a)|
  exact if h : S.Nonempty then S.min' h else 2 ^ m

private noncomputable def hitNextBool (m : ℕ) (η : ℝ) (f : SkorokhodD01) (a : ℕ) : Bool := by
  classical
  exact decide (∃ r ∈ Finset.Ioc a (2 ^ m), η ≤ |f (dyadicPt m r) - f (dyadicPt m a)|)

private lemma hitNextIdx_ge {m : ℕ} {η : ℝ} {f : SkorokhodD01} {a : ℕ} (ha : a ≤ 2 ^ m) :
    a ≤ hitNextIdx m η f a ∧ hitNextIdx m η f a ≤ 2 ^ m := by
  classical
  dsimp only [hitNextIdx]; split_ifs with h
  · have hmem := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
    exact ⟨hmem.1.le, hmem.2⟩
  · exact ⟨ha, le_rfl⟩

private lemma hitNextBool_eq_true_iff {m : ℕ} {η : ℝ} {f : SkorokhodD01} {a : ℕ} :
    hitNextBool m η f a = true ↔
      ∃ r ∈ Finset.Ioc a (2 ^ m), η ≤ |f (dyadicPt m r) - f (dyadicPt m a)| := by
  simp [hitNextBool]

private lemma hitNextIdx_lt_imp_abs {m : ℕ} {η : ℝ} {f : SkorokhodD01} {a : ℕ}
    (h : hitNextBool m η f a = true) :
    a < hitNextIdx m η f a ∧ hitNextIdx m η f a ≤ 2 ^ m ∧
      η ≤ |f (dyadicPt m (hitNextIdx m η f a)) - f (dyadicPt m a)| := by
  classical
  dsimp only [hitNextIdx]
  have hne : ((Finset.Ioc a (2 ^ m)).filter fun r ↦
      η ≤ |f (dyadicPt m r) - f (dyadicPt m a)|).Nonempty := by
    rcases hitNextBool_eq_true_iff.mp h with ⟨r, hr1, hr2⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨hr1, hr2⟩⟩
  rw [dite_eq_left hne]
  have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
  have hIoc := Finset.mem_Ioc.mp hmem.1
  exact ⟨hIoc.1, hIoc.2, hmem.2⟩

private lemma hitNextBool_false_of_ge {m : ℕ} {η : ℝ} (hη : 0 < η) {f : SkorokhodD01} {a : ℕ}
    (h : hitNextBool m η f a = false) {r : ℕ} (har : a ≤ r) (hr2 : r ≤ 2 ^ m) :
    |f (dyadicPt m r) - f (dyadicPt m a)| < η := by
  rcases eq_or_lt_of_le har with rfl | hlt
  · simpa using hη
  · by_contra! hle
    have hb : hitNextBool m η f a = true :=
      hitNextBool_eq_true_iff.mpr ⟨r, Finset.mem_Ioc.mpr ⟨hlt, hr2⟩, hle⟩
    rw [h] at hb; contradiction

private lemma lt_hitNextIdx_abs_lt {m : ℕ} {η : ℝ} (hη : 0 < η) {f : SkorokhodD01} {a r : ℕ}
    (har : a ≤ r) (hr : r < hitNextIdx m η f a) :
    |f (dyadicPt m r) - f (dyadicPt m a)| < η := by
  classical
  rcases eq_or_lt_of_le har with rfl | hlt
  · simpa using hη
  · by_contra! hle
    have hnot : r < 2 ^ m := hr.trans_le (by
      dsimp only [hitNextIdx]; split_ifs with hne
      · exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1).2
      · exact le_rfl)
    have hmem : r ∈ (Finset.Ioc a (2 ^ m)).filter fun s ↦
        η ≤ |f (dyadicPt m s) - f (dyadicPt m a)| :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt, hnot.le⟩, hle⟩
    have hle_min : hitNextIdx m η f a ≤ r := by
      dsimp only [hitNextIdx]
      rw [dite_eq_left ⟨r, hmem⟩]
      exact Finset.min'_le _ r hmem
    omega

private lemma firstExceedAfter_isFiniteStoppingTimeOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration I mΩ} {X : Ω → SkorokhodD01}
    (hX_adapt : ∀ t : I, Measurable[ℱ t] (fun ω ↦ X ω t))
    (m a : ℕ) (ha : a ≤ 2 ^ m) (η : ℝ) :
    IsFiniteStoppingTimeOn ℱ (fun ω ↦ dyadicPt m (hitNextIdx m η (X ω) a)) := by
  refine ⟨((Finset.range (2 ^ m + 1)).image (dyadicPt m)).finite_toSet.subset ?_, ?_⟩
  · rintro _ ⟨ω, rfl⟩
    simp only [Finset.coe_image, Finset.coe_range, mem_image, mem_Iio]
    exact ⟨hitNextIdx m η (X ω) a, Nat.lt_succ_of_le (hitNextIdx_ge ha).2, rfl⟩
  refine isStoppingTime_coe fun t ↦ ?_
  by_cases h1 : dyadicPt m (2 ^ m) ≤ t
  · have huniv : {ω | dyadicPt m (hitNextIdx m η (X ω) a) ≤ t} = Set.univ := by
      ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact (dyadicPt_mono (hitNextIdx_ge ha).2).trans h1
    rw [huniv]; exact MeasurableSet.univ
  · have hnot : ¬ dyadicPt m (2 ^ m) ≤ t := h1
    have hset : {ω | dyadicPt m (hitNextIdx m η (X ω) a) ≤ t} =
        ⋃ q ∈ (Finset.Ioc a (2 ^ m)).filter (fun q ↦ dyadicPt m q ≤ t),
          {ω | η ≤ |X ω (dyadicPt m q) - X ω (dyadicPt m a)|} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · intro hle
        classical
        dsimp only [hitNextIdx] at hle
        split_ifs at hle with hne
        · have hmin' := Finset.mem_filter.mp (Finset.min'_mem _ hne)
          exact ⟨_, ⟨Finset.mem_Ioc.mp hmin'.1, hle⟩, hmin'.2⟩
        · exact False.elim (hnot hle)
      · rintro ⟨q, ⟨⟨haq, hq2⟩, hqt⟩, hηq⟩
        have hle_idx : hitNextIdx m η (X ω) a ≤ q := by
          classical
          dsimp only [hitNextIdx]
          have hmem : q ∈ (Finset.Ioc a (2 ^ m)).filter fun s ↦
              η ≤ |X ω (dyadicPt m s) - X ω (dyadicPt m a)| :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨haq, hq2⟩, hηq⟩
          rw [dite_eq_left ⟨q, hmem⟩]
          exact Finset.min'_le _ q hmem
        exact (dyadicPt_mono hle_idx).trans hqt
    rw [hset]
    refine Finset.measurableSet_biUnion _ fun q hq ↦ ?_
    have hq_mem := Finset.mem_filter.mp hq
    have hq_Ioc := Finset.mem_Ioc.mp hq_mem.1
    have hX_q : Measurable[ℱ t] (fun ω ↦ X ω (dyadicPt m q)) :=
      (hX_adapt (dyadicPt m q)).mono (ℱ.mono hq_mem.2) le_rfl
    have hX_a : Measurable[ℱ t] (fun ω ↦ X ω (dyadicPt m a)) :=
      (hX_adapt (dyadicPt m a)).mono (ℱ.mono ((dyadicPt_mono hq_Ioc.1.le).trans hq_mem.2)) le_rfl
    exact measurableSet_le measurable_const (_root_.continuous_abs.measurable.comp (hX_q.sub hX_a))

private noncomputable def hitSeqIdx (m : ℕ) (η : ℝ) (f : SkorokhodD01) : ℕ → ℕ
  | 0 => 0
  | k + 1 => hitNextIdx m η f (hitSeqIdx m η f k)

private lemma hitSeqIdx_le_two_pow (m : ℕ) (η : ℝ) (f : SkorokhodD01) :
    ∀ k, hitSeqIdx m η f k ≤ 2 ^ m
  | 0 => Nat.zero_le _
  | k + 1 => (hitNextIdx_ge (hitSeqIdx_le_two_pow m η f k)).2

private lemma hitSeqIdx_mono (m : ℕ) (η : ℝ) (f : SkorokhodD01) :
    Monotone (hitSeqIdx m η f) := monotone_nat_of_le_succ fun k ↦
  (hitNextIdx_ge (hitSeqIdx_le_two_pow m η f k)).1

private noncomputable def hitSeqTime (m : ℕ) (η : ℝ) (f : SkorokhodD01) (k : ℕ) : I :=
  dyadicPt m (hitSeqIdx m η f k)

private lemma hitSeqTime_isFiniteStoppingTimeOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration I mΩ} {X : Ω → SkorokhodD01}
    (hX_adapt : ∀ t : I, Measurable[ℱ t] (fun ω ↦ X ω t))
    (m : ℕ) (η : ℝ) (k : ℕ) :
    IsFiniteStoppingTimeOn ℱ (fun ω ↦ hitSeqTime m η (X ω) k) := by
  refine ⟨((Finset.range (2 ^ m + 1)).image (dyadicPt m)).finite_toSet.subset ?_, ?_⟩
  · rintro _ ⟨ω, rfl⟩
    simp only [Finset.coe_image, Finset.coe_range, mem_image, mem_Iio, hitSeqTime]
    exact ⟨hitSeqIdx m η (X ω) k, Nat.lt_succ_of_le (hitSeqIdx_le_two_pow m η (X ω) k), rfl⟩
  refine isStoppingTime_coe ?_
  induction k with
  | zero =>
    intro t
    have huniv : {ω : Ω | hitSeqTime m η (X ω) 0 ≤ t} = Set.univ := by
      ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true, hitSeqTime, hitSeqIdx, dyadicPt_zero]
      exact unitInterval.nonneg'
    rw [huniv]; exact MeasurableSet.univ
  | succ k ih =>
    have ih_eq : ∀ s : I, ∀ r : ℕ, r ≤ 2 ^ m → dyadicPt m r ≤ s →
        MeasurableSet[ℱ s] {ω | hitSeqIdx m η (X ω) k = r} := by
      intro s r hr2 hrs
      by_cases hr0 : r = 0
      · subst hr0
        have heq : {ω | hitSeqIdx m η (X ω) k = 0} =
            {ω | hitSeqTime m η (X ω) k ≤ dyadicPt m 0} := by
          ext ω; simp only [mem_ofPred_eq, hitSeqTime]
          refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
          have h0 : (dyadicPt m (hitSeqIdx m η (X ω) k) : ℝ) ≤ (dyadicPt m 0 : ℝ) := h
          rw [dyadicPt_val_of_le (hitSeqIdx_le_two_pow m η (X ω) k),
            dyadicPt_val_of_le (Nat.zero_le _), Nat.cast_zero, zero_div] at h0
          have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
          have hcast_nonpos : ((hitSeqIdx m η (X ω) k : ℕ) : ℝ) ≤ 0 :=
            nonpos_of_mul_nonpos_left (by simpa [div_eq_mul_inv] using h0) (inv_pos.mpr h2m_pos)
          exact Nat.le_zero.mp (by exact_mod_cast hcast_nonpos)
        rw [heq]
        exact ℱ.mono hrs _ (ih (dyadicPt m 0))
      · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
        have heq : {ω | hitSeqIdx m η (X ω) k = r} =
            {ω | hitSeqTime m η (X ω) k ≤ dyadicPt m r} \
            {ω | hitSeqTime m η (X ω) k ≤ dyadicPt m (r - 1)} := by
          ext ω; simp only [Set.mem_sdiff, mem_ofPred_eq, hitSeqTime]
          constructor
          · rintro rfl
            exact ⟨le_rfl, not_le.mpr (dyadicPt_strictMono (Nat.sub_lt hr_pos one_pos) hr2)⟩
          · rintro ⟨hle, hgt⟩
            have hle' : hitSeqIdx m η (X ω) k ≤ r := by
              by_contra! h1
              exact not_le_of_gt (dyadicPt_strictMono h1 (hitSeqIdx_le_two_pow m η (X ω) k)) hle
            have hgt' : r - 1 < hitSeqIdx m η (X ω) k := by
              by_contra! h2
              exact hgt (dyadicPt_mono h2)
            omega
        rw [heq]
        exact (ℱ.mono hrs _ (ih (dyadicPt m r))).diff
          (ℱ.mono ((dyadicPt_mono (Nat.sub_le r 1)).trans hrs) _ (ih (dyadicPt m (r - 1))))
    intro t
    let R : Finset ℕ := (Finset.range (2 ^ m + 1)).filter fun r ↦ dyadicPt m r ≤ t
    have heq : {ω | hitSeqTime m η (X ω) (k + 1) ≤ t} =
        ⋃ r ∈ R, {ω | hitSeqIdx m η (X ω) k = r} ∩
          {ω | dyadicPt m (hitNextIdx m η (X ω) r) ≤ t} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, Finset.mem_filter, Finset.mem_range,
        R, hitSeqTime, hitSeqIdx]
      constructor
      · intro hle
        have hk_le_hit : hitSeqIdx m η (X ω) k ≤ hitNextIdx m η (X ω) (hitSeqIdx m η (X ω) k) :=
          (hitNextIdx_ge (hitSeqIdx_le_two_pow m η (X ω) k)).1
        exact ⟨hitSeqIdx m η (X ω) k,
          ⟨Nat.lt_succ_of_le (hitSeqIdx_le_two_pow m η (X ω) k),
            (dyadicPt_mono hk_le_hit).trans hle⟩,
          rfl, hle⟩
      · rintro ⟨r, _, rfl, hle⟩; exact hle
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun r hr ↦ ?_
    have hr_mem := Finset.mem_filter.mp hr
    have hr2 : r ≤ 2 ^ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem.1)
    exact (ih_eq t r hr2 hr_mem.2).inter
      ((firstExceedAfter_isFiniteStoppingTimeOn hX_adapt m r hr2 η).measurableSet_le t)

private lemma hitSeqIdx_eq_measurableSet {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration I mΩ} {X : Ω → SkorokhodD01}
    (hX_adapt : ∀ t : I, Measurable[ℱ t] (fun ω ↦ X ω t))
    (m : ℕ) (η : ℝ) (k r : ℕ) (hr : r ≤ 2 ^ m) :
    MeasurableSet[mΩ] {ω | hitSeqIdx m η (X ω) k = r} := by
  have hτ := hitSeqTime_isFiniteStoppingTimeOn hX_adapt m η k
  have h1 : MeasurableSet[mΩ] {ω | hitSeqTime m η (X ω) k = dyadicPt m r} := by
    have hs := hτ.isStoppingTime.measurableSet_eq_of_countable_range
      (hτ.finite_range.image (fun x : I ↦ (x : WithTop I)) |>.countable.mono
        (by rintro _ ⟨ω, rfl⟩; exact ⟨hitSeqTime m η (X ω) k, ⟨ω, rfl⟩, rfl⟩)) (dyadicPt m r)
    simpa using ℱ.le (dyadicPt m r) _ hs
  convert h1 using 1
  ext ω; simp only [mem_ofPred_eq, hitSeqTime]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have heq : (dyadicPt m (hitSeqIdx m η (X ω) k) : ℝ) = (dyadicPt m r : ℝ) :=
    congrArg Subtype.val h
  rw [dyadicPt_val_of_le (hitSeqIdx_le_two_pow m η (X ω) k), dyadicPt_val_of_le hr] at heq
  exact Nat.cast_injective ((div_left_inj₀ (by positivity : (2 : ℝ) ^ m ≠ 0)).mp heq)

private lemma hitNextBool_measurableSet {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration I mΩ} {X : Ω → SkorokhodD01}
    (hX_adapt : ∀ t : I, Measurable[ℱ t] (fun ω ↦ X ω t))
    (m : ℕ) (η : ℝ) (k : ℕ) :
    MeasurableSet[mΩ] {ω | hitNextBool m η (X ω) (hitSeqIdx m η (X ω) k) = true} := by
  have heq : {ω | hitNextBool m η (X ω) (hitSeqIdx m η (X ω) k) = true} =
      ⋃ a ∈ Finset.range (2 ^ m + 1),
        ({ω | hitSeqIdx m η (X ω) k = a} ∩
          ⋃ r ∈ Finset.Ioc a (2 ^ m), {ω | η ≤ |X ω (dyadicPt m r) - X ω (dyadicPt m a)|}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, Finset.mem_range, Finset.mem_Ioc,
      hitNextBool_eq_true_iff]
    constructor
    · rintro ⟨r, hr, hη⟩
      exact ⟨hitSeqIdx m η (X ω) k, Nat.lt_succ_of_le (hitSeqIdx_le_two_pow m η (X ω) k), rfl,
        r, hr, hη⟩
    · rintro ⟨a, _, rfl, r, hr, hη⟩
      exact ⟨r, hr, hη⟩
  rw [heq]
  have hX_m : ∀ t : I, Measurable[mΩ] (fun ω ↦ X ω t) := fun t ↦ (hX_adapt t).mono (ℱ.le t) le_rfl
  refine Finset.measurableSet_biUnion _ fun a ha ↦ ?_
  refine (hitSeqIdx_eq_measurableSet hX_adapt m η k a
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))).inter ?_
  exact Finset.measurableSet_biUnion _ fun r _ ↦
    measurableSet_le measurable_const
      (_root_.continuous_abs.measurable.comp ((hX_m (dyadicPt m r)).sub (hX_m (dyadicPt m a))))

private lemma hitStep_short_measurableSet {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration I mΩ} {X : Ω → SkorokhodD01}
    (hX_adapt : ∀ t : I, Measurable[ℱ t] (fun ω ↦ X ω t))
    (m : ℕ) (η : ℝ) (k L : ℕ) :
    MeasurableSet[mΩ] {ω | hitNextBool m η (X ω) (hitSeqIdx m η (X ω) k) = true ∧
      hitSeqIdx m η (X ω) (k + 1) - hitSeqIdx m η (X ω) k ≤ L} := by
  rw [show {ω | hitNextBool m η (X ω) (hitSeqIdx m η (X ω) k) = true ∧
      hitSeqIdx m η (X ω) (k + 1) - hitSeqIdx m η (X ω) k ≤ L} =
      {ω | hitNextBool m η (X ω) (hitSeqIdx m η (X ω) k) = true} ∩
        {ω | hitSeqIdx m η (X ω) (k + 1) - hitSeqIdx m η (X ω) k ≤ L} from rfl]
  refine (hitNextBool_measurableSet hX_adapt m η k).inter ?_
  have heq : {ω | hitSeqIdx m η (X ω) (k + 1) - hitSeqIdx m η (X ω) k ≤ L} =
      ⋃ a ∈ Finset.range (2 ^ m + 1), ⋃ b ∈ (Finset.range (2 ^ m + 1)).filter (· - a ≤ L),
        ({ω | hitSeqIdx m η (X ω) k = a} ∩ {ω | hitSeqIdx m η (X ω) (k + 1) = b}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hle
      exact ⟨hitSeqIdx m η (X ω) k, Nat.lt_succ_of_le (hitSeqIdx_le_two_pow m η (X ω) k),
        hitSeqIdx m η (X ω) (k + 1),
        ⟨Nat.lt_succ_of_le (hitSeqIdx_le_two_pow m η (X ω) (k + 1)), hle⟩, rfl, rfl⟩
    · rintro ⟨a, _, b, ⟨_, hle⟩, rfl, rfl⟩; exact hle
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun a ha ↦ Finset.measurableSet_biUnion _ fun b hb ↦ ?_
  exact (hitSeqIdx_eq_measurableSet hX_adapt m η k a
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))).inter
    (hitSeqIdx_eq_measurableSet hX_adapt m η (k + 1) b
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)))

private noncomputable def clampShiftI (t : I) (θ : ℝ) : I :=
  ⟨min 1 ((t : ℝ) + max 0 θ), le_min zero_le_one (add_nonneg t.2.1 (le_max_left 0 θ)),
    min_le_left _ _⟩

private lemma clampShiftI_eq {t : I} {θ : ℝ} (hθ : 0 ≤ θ) :
    clampShiftI t θ =
      ⟨min 1 ((t : ℝ) + θ), le_min zero_le_one (add_nonneg t.2.1 hθ), min_le_left _ _⟩ := by
  ext1; simp [clampShiftI, max_eq_right hθ]

private lemma hitStep_fubini_sum_le (m : ℕ) {η : ℝ} (f : SkorokhodD01) (k L : ℕ)
    (hshort : hitNextBool m η f (hitSeqIdx m η f k) = true ∧
      hitSeqIdx m η f (k + 1) - hitSeqIdx m η f k ≤ L) :
    (L : ℝ) ≤
      (∑ j' ∈ Finset.range (2 * L),
        if η / 2 ≤ |f (clampShiftI (hitSeqTime m η f k) ((j' : ℝ) / (2 : ℝ) ^ m)) -
            f (hitSeqTime m η f k)|
        then (1 : ℝ) else 0) +
      (∑ j ∈ Finset.range L,
        if η / 2 ≤ |f (clampShiftI (hitSeqTime m η f (k + 1)) ((j : ℝ) / (2 : ℝ) ^ m)) -
            f (hitSeqTime m η f (k + 1))|
        then (1 : ℝ) else 0) := by
  let a := hitSeqIdx m η f k
  let b := hitSeqIdx m η f (k + 1)
  have hhit := hitNextIdx_lt_imp_abs hshort.1
  have hab_lt : a < b := hhit.1
  have hb_le : b ≤ 2 ^ m := hhit.2.1
  have ha_le : a ≤ 2 ^ m := hab_lt.le.trans hb_le
  have hdiff : η ≤ |f (dyadicPt m b) - f (dyadicPt m a)| := hhit.2.2
  let d : ℕ := b - a
  have hd_le : d ≤ L := hshort.2
  let g1 : ℕ → ℝ := fun j' ↦
    if η / 2 ≤ |f (clampShiftI (hitSeqTime m η f k) ((j' : ℝ) / (2 : ℝ) ^ m)) -
        f (hitSeqTime m η f k)|
    then 1 else 0
  let g2 : ℕ → ℝ := fun j ↦
    if η / 2 ≤ |f (clampShiftI (hitSeqTime m η f (k + 1)) ((j : ℝ) / (2 : ℝ) ^ m)) -
        f (hitSeqTime m η f (k + 1))|
    then 1 else 0
  have hpoint : ∀ j ∈ Finset.range L, (1 : ℝ) ≤ g1 (d + j) + g2 j := by
    intro j _
    let s : I := clampShiftI (hitSeqTime m η f (k + 1)) ((j : ℝ) / (2 : ℝ) ^ m)
    have hs_eq : clampShiftI (hitSeqTime m η f k) (((d + j : ℕ) : ℝ) / (2 : ℝ) ^ m) = s := by
      ext1; dsimp only [clampShiftI, hitSeqTime, s]
      rw [max_eq_right (by positivity), max_eq_right (by positivity),
        dyadicPt_val_of_le ha_le, dyadicPt_val_of_le hb_le]
      congr 1; push_cast [d, Nat.cast_sub hab_lt.le]; ring
    have htri : η ≤ |f s - f (dyadicPt m a)| + |f s - f (dyadicPt m b)| := by
      calc η ≤ |f (dyadicPt m b) - f (dyadicPt m a)| := hdiff
        _ ≤ |f (dyadicPt m b) - f s| + |f s - f (dyadicPt m a)| := abs_sub_le _ _ _
        _ = |f s - f (dyadicPt m a)| + |f s - f (dyadicPt m b)| := by
            rw [abs_sub_comm (f (dyadicPt m b)), add_comm]
    dsimp only [g1, g2]
    change (1 : ℝ) ≤
      (if η / 2 ≤ |f (clampShiftI (hitSeqTime m η f k) (((d + j : ℕ) : ℝ) / (2 : ℝ) ^ m)) -
          f (dyadicPt m a)| then 1 else 0) +
      (if η / 2 ≤ |f s - f (dyadicPt m b)| then 1 else 0)
    rw [hs_eq]
    by_cases h1 : η / 2 ≤ |f s - f (dyadicPt m a)|
    · rw [ite_eq_left h1]; split_ifs <;> norm_num
    · have h2 : η / 2 ≤ |f s - f (dyadicPt m b)| := by linarith
      rw [ite_eq_right h1, ite_eq_left h2]; norm_num
  have hsumL : (L : ℝ) ≤ (∑ j ∈ Finset.range L, g1 (d + j)) + (∑ j ∈ Finset.range L, g2 j) := by
    simpa [Finset.sum_add_distrib] using Finset.sum_le_sum hpoint
  have hsum_shift : ∑ j ∈ Finset.range L, g1 (d + j) ≤ ∑ j' ∈ Finset.range (2 * L), g1 j' := by
    rw [← Finset.sum_image (f := g1) (s := Finset.range L) (g := fun j ↦ d + j)
      (fun _ _ _ _ hxy ↦ Nat.add_left_cancel hxy)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      exact Finset.mem_range.mpr (by linarith [Finset.mem_range.mp hj, hd_le]))
      (fun _ _ _ ↦ by dsimp only [g1]; split_ifs <;> norm_num)
  exact hsumL.trans (add_le_add hsum_shift le_rfl)

private lemma hitStep_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration I inferInstance} {X : Ω → SkorokhodD01}
    (hX_adapt : ∀ t : I, Measurable[ℱ t] (fun ω ↦ X ω t))
    (m L : ℕ) (hL_pos : 1 ≤ L) {η θ₀ : ℝ} (h2L : 2 * (L : ℝ) / (2 : ℝ) ^ m ≤ θ₀)
    {p : ℝ} (hp : ∀ τ : Ω → I, IsFiniteStoppingTimeOn ℱ τ →
      ∀ (θ : ℝ) (hθ : 0 ≤ θ), θ ≤ θ₀ →
        P.real {ω | η / 2 ≤ |X ω ⟨min 1 ((τ ω : ℝ) + θ),
          le_min zero_le_one (add_nonneg (τ ω).2.1 hθ), min_le_left _ _⟩ - X ω (τ ω)|} ≤ p)
    (k : ℕ) :
    P.real {ω | hitNextBool m η (X ω) (hitSeqIdx m η (X ω) k) = true ∧
      hitSeqIdx m η (X ω) (k + 1) - hitSeqIdx m η (X ω) k ≤ L} ≤ 3 * p := by
  let E := {ω : Ω | hitNextBool m η (X ω) (hitSeqIdx m η (X ω) k) = true ∧
    hitSeqIdx m η (X ω) (k + 1) - hitSeqIdx m η (X ω) k ≤ L}
  have hE_meas : MeasurableSet E := hitStep_short_measurableSet hX_adapt m η k L
  have hX_meas : ∀ t : I, Measurable (fun ω ↦ X ω t) := fun t ↦ (hX_adapt t).mono (ℱ.le t) le_rfl
  let g1 : ℕ → Ω → ℝ := fun j' ω ↦
    if η / 2 ≤ |X ω (clampShiftI (hitSeqTime m η (X ω) k) ((j' : ℝ) / (2 : ℝ) ^ m)) -
        X ω (hitSeqTime m η (X ω) k)| then 1 else 0
  let g2 : ℕ → Ω → ℝ := fun j ω ↦
    if η / 2 ≤ |X ω (clampShiftI (hitSeqTime m η (X ω) (k + 1)) ((j : ℝ) / (2 : ℝ) ^ m)) -
        X ω (hitSeqTime m η (X ω) (k + 1))| then 1 else 0
  have hS_meas : ∀ r j, MeasurableSet {ω : Ω | η / 2 ≤
      |X ω (clampShiftI (hitSeqTime m η (X ω) r) ((j : ℝ) / (2 : ℝ) ^ m)) -
        X ω (hitSeqTime m η (X ω) r)|} := fun r j ↦ by
    rw [show {ω : Ω | η / 2 ≤
        |X ω (clampShiftI (hitSeqTime m η (X ω) r) ((j : ℝ) / (2 : ℝ) ^ m)) -
          X ω (hitSeqTime m η (X ω) r)|} =
        ⋃ a ∈ Finset.range (2 ^ m + 1), {ω | hitSeqIdx m η (X ω) r = a} ∩
          {ω | η / 2 ≤ |X ω (clampShiftI (dyadicPt m a) ((j : ℝ) / (2 : ℝ) ^ m)) -
            X ω (dyadicPt m a)|} by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, Finset.mem_range]
      exact ⟨fun h ↦ ⟨hitSeqIdx m η (X ω) r,
          Nat.lt_succ_of_le (hitSeqIdx_le_two_pow m η (X ω) r), rfl, h⟩,
        fun ⟨a, _, ha, h⟩ ↦ by simpa [hitSeqTime, ha] using h⟩]
    exact Finset.measurableSet_biUnion _ fun a ha ↦
      (hitSeqIdx_eq_measurableSet hX_adapt m η r a
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))).inter
        (measurableSet_le measurable_const
          (_root_.continuous_abs.measurable.comp ((hX_meas _).sub (hX_meas _))))
  have hτ_int : ∀ r j, Integrable (fun ω ↦
      if η / 2 ≤ |X ω (clampShiftI (hitSeqTime m η (X ω) r) ((j : ℝ) / (2 : ℝ) ^ m)) -
          X ω (hitSeqTime m η (X ω) r)| then (1 : ℝ) else 0) P := fun r j ↦
    Integrable.of_bound
      ((Measurable.ite (hS_meas r j) measurable_const measurable_const).aestronglyMeasurable)
      1 (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
  have hint1 : ∀ j' ∈ Finset.range (2 * L), Integrable (g1 j') P := fun j' _ ↦ hτ_int k j'
  have hint2 : ∀ j ∈ Finset.range L, Integrable (g2 j) P := fun j _ ↦ hτ_int (k + 1) j
  have hle_pt : ∀ ω, E.indicator (fun _ ↦ (L : ℝ)) ω ≤
      (∑ j' ∈ Finset.range (2 * L), g1 j' ω) + (∑ j ∈ Finset.range L, g2 j ω) := fun ω ↦ by
    dsimp only [Set.indicator]; split_ifs with hω
    · exact hitStep_fubini_sum_le m (X ω) k L hω
    · exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ by dsimp only [g1]; split_ifs <;> norm_num)
        (Finset.sum_nonneg fun _ _ ↦ by dsimp only [g2]; split_ifs <;> norm_num)
  have hint_le : (L : ℝ) * P.real E ≤
      (∑ j' ∈ Finset.range (2 * L), ∫ ω, g1 j' ω ∂P) +
        (∑ j ∈ Finset.range L, ∫ ω, g2 j ω ∂P) := by
    have hsum_int : Integrable (fun ω ↦ (∑ j' ∈ Finset.range (2 * L), g1 j' ω) +
        (∑ j ∈ Finset.range L, g2 j ω)) P :=
      (integrable_finsetSum _ hint1).add (integrable_finsetSum _ hint2)
    have h1 := integral_mono ((integrable_const (L : ℝ)).indicator hE_meas) hsum_int hle_pt
    rwa [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm,
      integral_add (integrable_finsetSum _ hint1) (integrable_finsetSum _ hint2),
      integral_finsetSum _ hint1, integral_finsetSum _ hint2] at h1
  have hterm : ∀ (r j : ℕ), (j : ℝ) ≤ 2 * (L : ℝ) →
      ∫ ω, (if η / 2 ≤ |X ω (clampShiftI (hitSeqTime m η (X ω) r) ((j : ℝ) / (2 : ℝ) ^ m)) -
          X ω (hitSeqTime m η (X ω) r)| then (1 : ℝ) else 0) ∂P ≤ p := fun r j hj_le ↦ by
    let Sr : Set Ω := {ω | η / 2 ≤
      |X ω (clampShiftI (hitSeqTime m η (X ω) r) ((j : ℝ) / (2 : ℝ) ^ m)) -
        X ω (hitSeqTime m η (X ω) r)|}
    rw [show (fun ω ↦ if η / 2 ≤
          |X ω (clampShiftI (hitSeqTime m η (X ω) r) ((j : ℝ) / (2 : ℝ) ^ m)) -
            X ω (hitSeqTime m η (X ω) r)| then (1 : ℝ) else 0) =
        Sr.indicator (fun _ ↦ (1 : ℝ)) by ext ω; simp [Sr, Set.indicator],
      integral_indicator (hS_meas r j), setIntegral_const, smul_eq_mul, mul_one]
    have hSr_eq : P.real Sr ≤ p := by
      dsimp only [Sr]
      simp_rw [clampShiftI_eq (by positivity : (0 : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ m)]
      exact hp _ (hitSeqTime_isFiniteStoppingTimeOn hX_adapt m η r) ((j : ℝ) / (2 : ℝ) ^ m)
        (by positivity) ((div_le_div_of_nonneg_right hj_le (by positivity)).trans h2L)
    exact hSr_eq
  have hsum_le : (L : ℝ) * P.real E ≤ (3 * (L : ℝ)) * p := by
    calc (L : ℝ) * P.real E
        ≤ (∑ _ ∈ Finset.range (2 * L), p) + (∑ _ ∈ Finset.range L, p) :=
          hint_le.trans (add_le_add
            (Finset.sum_le_sum fun j' hj' ↦
              hterm k j' (by exact_mod_cast (Finset.mem_range.mp hj').le))
            (Finset.sum_le_sum fun j hj ↦ hterm (k + 1) j (by
              have := (Finset.mem_range.mp hj).le
              exact_mod_cast this.trans (by omega))))
      _ = (3 * (L : ℝ)) * p := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hL_real : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  nlinarith

private structure DyadicGridGood (m K L : ℕ) (η : ℝ) (f : SkorokhodD01) : Prop where
  has_false : ∃ k < K, hitNextBool m η f (hitSeqIdx m η f k) = false
  no_short : ∀ k < K, ¬ (hitNextBool m η f (hitSeqIdx m η f k) = true ∧
    hitSeqIdx m η f (k + 1) - hitSeqIdx m η f k ≤ L)
  end_small : ∀ s : ℕ, 2 ^ m - 2 * L ≤ s → s ≤ 2 ^ m →
    |f (dyadicPt m s) - f (dyadicPt m (2 ^ m - 2 * L))| < η

private lemma partition_of_capped_hitSeq {m K L p : ℕ} {η : ℝ} (hη : 0 < η)
    {f : SkorokhodD01} (hpK : p ≤ K)
    (hgap_all : ∀ j : Fin (p + 1),
      L < (if j.succ.1 = p + 1 then 2 ^ m else hitSeqIdx m η f j.succ.1) -
        hitSeqIdx m η f j.1)
    (hlast : ∀ u v : ℕ, hitSeqIdx m η f p ≤ u → u ≤ 2 ^ m →
      hitSeqIdx m η f p ≤ v → v ≤ 2 ^ m → |f (dyadicPt m u) - f (dyadicPt m v)| < 6 * η) :
    ∃ (q : ℕ) (t : Fin (q + 2) → I),
      q ≤ K ∧ t 0 = 0 ∧ t (Fin.last (q + 1)) = 1 ∧
      (∀ j : Fin (q + 1), (L : ℝ) / (2 : ℝ) ^ m < (t j.succ : ℝ) - (t j.castSucc : ℝ)) ∧
      ∀ (j : Fin (q + 1)) (u v : ℕ), u ≤ 2 ^ m → v ≤ 2 ^ m →
        t j.castSucc ≤ dyadicPt m u → dyadicPt m u < t j.succ →
        t j.castSucc ≤ dyadicPt m v → dyadicPt m v < t j.succ →
        |f (dyadicPt m u) - f (dyadicPt m v)| < 6 * η := by
  let idx : Fin (p + 2) → ℕ := fun i ↦ if i.1 = p + 1 then 2 ^ m else hitSeqIdx m η f i.1
  let t : Fin (p + 2) → I := fun i ↦ dyadicPt m (idx i)
  refine ⟨p, t, hpK, by simp [t, idx, hitSeqIdx, dyadicPt_zero],
    by simp [t, idx, dyadicPt_two_pow], fun j ↦ ?_, fun j u v hu2m hv2m hu1 hu2 hv1 hv2 ↦ ?_⟩
  · change (L : ℝ) / (2 : ℝ) ^ m <
      (dyadicPt m (idx j.succ) : ℝ) - (dyadicPt m (idx j.castSucc) : ℝ)
    have hcs : idx j.castSucc = hitSeqIdx m η f j.1 := by
      dsimp only [idx]; rw [Fin.val_castSucc, ite_eq_right (fun h ↦ (j.isLt.ne h).elim)]
    have hgap_idx : L < idx j.succ - idx j.castSucc := hcs ▸ hgap_all j
    have hle1 : idx j.castSucc ≤ 2 ^ m := hcs ▸ hitSeqIdx_le_two_pow m η f j.1
    have hle2 : idx j.succ ≤ 2 ^ m := by
      dsimp only [idx]; split_ifs; exacts [le_rfl, hitSeqIdx_le_two_pow m η f _]
    rw [dyadicPt_val_of_le hle2, dyadicPt_val_of_le hle1, ← sub_div]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    have hle_cs : idx j.castSucc ≤ idx j.succ := by omega
    rw [← Nat.cast_sub hle_cs]; exact_mod_cast hgap_idx
  · have hcs : idx j.castSucc = hitSeqIdx m η f j.1 := by
      dsimp only [idx]; rw [Fin.val_castSucc, ite_eq_right (fun h ↦ (j.isLt.ne h).elim)]
    have hge_j : ∀ {w : ℕ}, t j.castSucc ≤ dyadicPt m w → hitSeqIdx m η f j.1 ≤ w := fun hw ↦ by
      by_contra! hlt
      change dyadicPt m (idx j.castSucc) ≤ dyadicPt m _ at hw; rw [hcs] at hw
      exact not_le_of_gt (dyadicPt_strictMono hlt (hitSeqIdx_le_two_pow m η f j.1)) hw
    have hau := hge_j hu1; have hav := hge_j hv1
    by_cases hs : j.succ.1 = p + 1
    · have hj_eq : j.1 = p := Nat.succ_injective hs
      rw [hj_eq] at hau hav; exact hlast u v hau hu2m hav hv2m
    · have hsucc_idx : idx j.succ = hitNextIdx m η f (hitSeqIdx m η f j.1) := by
        dsimp only [idx]; rw [ite_eq_right hs, Fin.val_succ, hitSeqIdx]
      have hlt_next : ∀ {w : ℕ}, dyadicPt m w < t j.succ →
          w < hitNextIdx m η f (hitSeqIdx m η f j.1) := fun hw ↦ by
        by_contra! hle
        change dyadicPt m _ < dyadicPt m (idx j.succ) at hw; rw [hsucc_idx] at hw
        exact not_lt_of_ge (dyadicPt_mono hle) hw
      linarith [lt_hitNextIdx_abs_lt hη hau (hlt_next hu2),
        lt_hitNextIdx_abs_lt hη hav (hlt_next hv2),
        abs_sub_le (f (dyadicPt m u)) (f (dyadicPt m (hitSeqIdx m η f j.1))) (f (dyadicPt m v)),
        abs_sub_comm (f (dyadicPt m v)) (f (dyadicPt m (hitSeqIdx m η f j.1)))]

private lemma dyadicGridGood_imp_partition {m K L : ℕ} {η : ℝ} (hη : 0 < η)
    (hL_pos : 1 ≤ L) (hL_le : 4 * L < 2 ^ m)
    {f : SkorokhodD01} (hf : DyadicGridGood m K L η f) :
    ∃ (p : ℕ) (t : Fin (p + 2) → I),
      p ≤ K ∧ t 0 = 0 ∧ t (Fin.last (p + 1)) = 1 ∧
      (∀ j : Fin (p + 1), (L : ℝ) / (2 : ℝ) ^ m < (t j.succ : ℝ) - (t j.castSucc : ℝ)) ∧
      ∀ (j : Fin (p + 1)) (u v : ℕ), u ≤ 2 ^ m → v ≤ 2 ^ m →
        t j.castSucc ≤ dyadicPt m u → dyadicPt m u < t j.succ →
        t j.castSucc ≤ dyadicPt m v → dyadicPt m v < t j.succ →
        |f (dyadicPt m u) - f (dyadicPt m v)| < 6 * η := by
  let S : Finset ℕ :=
    (Finset.range K).filter fun k ↦ hitNextBool m η f (hitSeqIdx m η f k) = false
  have hS : S.Nonempty := by
    rcases hf.has_false with ⟨k, hk1, hk2⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, hk2⟩⟩
  let r : ℕ := S.min' hS
  have hr_mem := Finset.mem_filter.mp (S.min'_mem hS)
  have hrK : r < K := Finset.mem_range.mp hr_mem.1
  have hr_false : hitNextBool m η f (hitSeqIdx m η f r) = false := hr_mem.2
  have hj_gap : ∀ j < r, L < hitSeqIdx m η f (j + 1) - hitSeqIdx m η f j := fun j hj ↦ by
    have hj_true : hitNextBool m η f (hitSeqIdx m η f j) = true := by
      by_contra hbf
      have hjS : j ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (hj.trans hrK), Bool.eq_false_iff.mpr hbf⟩
      exact absurd (Finset.min'_le S j hjS) (not_le_of_gt hj)
    have hns := hf.no_short j (hj.trans hrK)
    push Not at hns; exact hns hj_true
  by_cases htail_short : 2 ^ m - hitSeqIdx m η f r ≤ L
  · by_cases hr0 : r = 0
    · rw [hr0, hitSeqIdx, Nat.sub_zero] at htail_short; omega
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have hp1 : r - 1 + 1 = r := Nat.sub_add_cancel hr_pos
      have hnext_r : hitSeqIdx m η f r = hitNextIdx m η f (hitSeqIdx m η f (r - 1)) := by
        conv_lhs => rw [← hp1]
        rfl
      refine partition_of_capped_hitSeq (p := r - 1) hη (by omega) (fun j ↦ ?_)
        (fun u v hu1 hu2 hv1 hv2 ↦ ?_)
      · split_ifs with hs
        · have hj_last : j.1 + 1 = r := by simpa [hp1] using hs
          have hg := hj_gap j.1 (by omega)
          have hle_r := hitSeqIdx_le_two_pow m η f r
          rw [← hj_last] at hle_r; omega
        · exact hj_gap j.1 (by omega)
      · have hbridge : ∀ {w : ℕ}, hitSeqIdx m η f (r - 1) ≤ w → w ≤ 2 ^ m →
            |f (dyadicPt m w) - f (dyadicPt m (hitSeqIdx m η f (r - 1)))| < 3 * η := by
          intro w hwa hw2
          by_cases hwr : w < hitSeqIdx m η f r
          · exact (lt_hitNextIdx_abs_lt hη hwa (hnext_r ▸ hwr)).trans (by linarith)
          · have h_r_end := hitNextBool_false_of_ge hη hr_false (not_lt.mp hwr) hw2
            have h_r_le := hitSeqIdx_le_two_pow m η f r
            have h_r_ge : 2 ^ m ≤ L + hitSeqIdx m η f r := Nat.sub_le_iff_le_add.mp htail_short
            by_cases h_j_lt_anchor : hitSeqIdx m η f (r - 1) ≤ 2 ^ m - 2 * L
            · have h_r_anchor := hf.end_small (hitSeqIdx m η f r) (by omega) h_r_le
              have h_anchor_lt_r :
                  2 ^ m - 2 * L < hitNextIdx m η f (hitSeqIdx m η f (r - 1)) := by
                rw [← hnext_r]; omega
              have h_j_anchor := lt_hitNextIdx_abs_lt hη h_j_lt_anchor h_anchor_lt_r
              linarith [abs_sub_le (f (dyadicPt m w)) (f (dyadicPt m (hitSeqIdx m η f r)))
                  (f (dyadicPt m (hitSeqIdx m η f (r - 1)))),
                abs_sub_le (f (dyadicPt m (hitSeqIdx m η f r))) (f (dyadicPt m (2 ^ m - 2 * L)))
                  (f (dyadicPt m (hitSeqIdx m η f (r - 1))))]
            · have hw_anchor := hf.end_small w (by omega) hw2
              have hj_anchor := hf.end_small (hitSeqIdx m η f (r - 1)) (by omega)
                (hitSeqIdx_le_two_pow m η f (r - 1))
              linarith [abs_sub_le (f (dyadicPt m w)) (f (dyadicPt m (2 ^ m - 2 * L)))
                  (f (dyadicPt m (hitSeqIdx m η f (r - 1)))),
                abs_sub_comm (f (dyadicPt m (hitSeqIdx m η f (r - 1))))
                  (f (dyadicPt m (2 ^ m - 2 * L)))]
        linarith [hbridge hu1 hu2, hbridge hv1 hv2,
          abs_sub_le (f (dyadicPt m u)) (f (dyadicPt m (hitSeqIdx m η f (r - 1))))
            (f (dyadicPt m v)),
          abs_sub_comm (f (dyadicPt m v)) (f (dyadicPt m (hitSeqIdx m η f (r - 1))))]
  · refine partition_of_capped_hitSeq (p := r) hη hrK.le (fun j ↦ ?_)
      (fun u v hu1 hu2 hv1 hv2 ↦ ?_)
    · split_ifs with hs
      · rw [Nat.succ_injective hs]; omega
      · exact hj_gap j.1 (by
          have : j.1 ≠ r := fun h ↦ hs (by simp [h])
          have : j.1 < r + 1 := j.isLt
          omega)
    · linarith [hitNextBool_false_of_ge hη hr_false hu1 hu2,
        hitNextBool_false_of_ge hη hr_false hv1 hv2,
        abs_sub_le (f (dyadicPt m u)) (f (dyadicPt m (hitSeqIdx m η f r))) (f (dyadicPt m v)),
        abs_sub_comm (f (dyadicPt m v)) (f (dyadicPt m (hitSeqIdx m η f r)))]

private lemma exists_stepModulus_le_of_dyadicGridGood_io {f : SkorokhodD01} {ε θ : ℝ}
    (hε : 0 < ε) (hθ0 : 0 < θ) (K : ℕ)
    (hio : ∃ᶠ m in atTop,
      ∃ (p : ℕ) (t : Fin (p + 2) → I),
        p ≤ K ∧ t 0 = 0 ∧ t (Fin.last (p + 1)) = 1 ∧
        (∀ j : Fin (p + 1), θ < (t j.succ : ℝ) - (t j.castSucc : ℝ)) ∧
        ∀ (j : Fin (p + 1)) (u v : ℕ), u ≤ 2 ^ m → v ≤ 2 ^ m →
          t j.castSucc ≤ dyadicPt m u → dyadicPt m u < t j.succ →
          t j.castSucc ≤ dyadicPt m v → dyadicPt m v < t j.succ →
          |f (dyadicPt m u) - f (dyadicPt m v)| < 6 * (ε / 7)) :
    skorokhodStepModulus f (θ / 2) ≤ (13 / 14 : ℝ) * ε := by
  let goodPart (p₀ m : ℕ) : Prop := ∃ t : Fin (p₀ + 2) → I,
    t 0 = 0 ∧ t (Fin.last (p₀ + 1)) = 1 ∧
    (∀ j : Fin (p₀ + 1), θ < (t j.succ : ℝ) - (t j.castSucc : ℝ)) ∧
    ∀ (j : Fin (p₀ + 1)) (u v : ℕ), u ≤ 2 ^ m → v ≤ 2 ^ m →
      t j.castSucc ≤ dyadicPt m u → dyadicPt m u < t j.succ →
      t j.castSucc ≤ dyadicPt m v → dyadicPt m v < t j.succ →
      |f (dyadicPt m u) - f (dyadicPt m v)| < 6 * (ε / 7)
  have hfreq_fin : ∃ p₀ ≤ K, ∃ᶠ m in atTop, goodPart p₀ m := by
    by_contra! hall
    have hev : ∀ᶠ m in atTop, ∀ p₀ ∈ Finset.range (K + 1), ¬ goodPart p₀ m :=
      (eventually_all_finset _).mpr fun p₀ hp₀ ↦
        hall p₀ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp₀))
    obtain ⟨m, ⟨p, t, hpK, ht⟩, hm⟩ := (hio.and_eventually hev).exists
    exact hm p (Finset.mem_range.mpr (Nat.lt_succ_of_le hpK)) ⟨t, ht⟩
  rcases hfreq_fin with ⟨p, _, hfreq⟩
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose t ht0 ht1 hgap hosc using hφ
  obtain ⟨s, _, ψ, hψ_mono, hψ_tend⟩ :=
    (isCompact_univ_pi fun _ : Fin (p + 2) ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
      (x := fun n i ↦ (t n i : ℝ)) (fun n i _ ↦ (t n i).2)
  have hψ_coord : ∀ i : Fin (p + 2), Tendsto (fun n ↦ (t (ψ n) i : ℝ)) atTop (𝓝 (s i)) :=
    tendsto_pi_nhds.mp hψ_tend
  have hs_mem : ∀ i : Fin (p + 2), s i ∈ I := fun i ↦
    ⟨ge_of_tendsto (hψ_coord i) (Eventually.of_forall fun n ↦ (t (ψ n) i).2.1),
      le_of_tendsto (hψ_coord i) (Eventually.of_forall fun n ↦ (t (ψ n) i).2.2)⟩
  let sI : Fin (p + 2) → I := fun i ↦ ⟨s i, hs_mem i⟩
  have hs0 : sI 0 = 0 := Subtype.ext (tendsto_nhds_unique (hψ_coord 0)
    (by simp [fun n ↦ congrArg Subtype.val (ht0 (ψ n))]))
  have hs1 : sI (Fin.last (p + 1)) = 1 := Subtype.ext
    (tendsto_nhds_unique (hψ_coord (Fin.last (p + 1)))
      (by simp [fun n ↦ congrArg Subtype.val (ht1 (ψ n))]))
  have hs_gap : ∀ j : Fin (p + 1), θ / 2 < (sI j.succ : ℝ) - (sI j.castSucc : ℝ) := fun j ↦ by
    have hge : θ ≤ (sI j.succ : ℝ) - (sI j.castSucc : ℝ) :=
      ge_of_tendsto ((hψ_coord j.succ).sub (hψ_coord j.castSucc))
        (Eventually.of_forall fun n ↦ (hgap (ψ n) j).le)
    linarith
  refine skorokhodStepModulus_le_of_partition (k := p) (t := sI) (by positivity) hs0 hs1 hs_gap
    fun j u v hu1 hu2 hv1 hv2 ↦ ?_
  have h_pt_approx : ∀ w : I, sI j.castSucc ≤ w → w < sI j.succ →
      ∃ δw > 0, ∀ w' : I, w ≤ w' → (w' : ℝ) < (w : ℝ) + δw → |f w' - f w| < ε / 28 := by
    intro w _ hw2
    rcases Metric.tendsto_nhdsWithin_nhds.mp
      (f.isCadlag.tendsto_nhdsGT (hw2.trans_le (sI j.succ).2.2)) (ε / 28) (by positivity) with
      ⟨δw, hδw, hδw_lt⟩
    refine ⟨δw, hδw, fun w' hww' hdist ↦ ?_⟩
    rcases eq_or_lt_of_le hww' with rfl | hlt
    · rw [sub_self, abs_zero]; positivity
    · refine hδw_lt hlt ?_
      change |(w' : ℝ) - (w : ℝ)| < δw
      rw [abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hlt))]; linarith
  rcases h_pt_approx u hu1 hu2 with ⟨δu, hδu, hdu_lt⟩
  rcases h_pt_approx v hv1 hv2 with ⟨δv, hδv, hdv_lt⟩
  have h2pow : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (φ (ψ n))) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp
      (hφ_mono.comp hψ_mono).tendsto_atTop |>.congr fun n ↦ by simp
  have h_dyad : ∀ (w : I) (hw1 : sI j.castSucc ≤ w) (hw2 : w < sI j.succ) (δw : ℝ)
      (hδw : 0 < δw), ∀ᶠ n in atTop, ∃ k ≤ 2 ^ (φ (ψ n)),
        t (ψ n) j.castSucc ≤ dyadicPt (φ (ψ n)) k ∧
        dyadicPt (φ (ψ n)) k < t (ψ n) j.succ ∧
        w ≤ dyadicPt (φ (ψ n)) k ∧
        (dyadicPt (φ (ψ n)) k : ℝ) < (w : ℝ) + δw := by
    intro w hw1 hw2 δw hδw
    let d_right : ℝ := min δw ((sI j.succ : ℝ) - (w : ℝ))
    have hdr_pos : 0 < d_right := lt_min hδw (sub_pos.mpr hw2)
    have hpow_ev := h2pow.eventually (Iio_mem_nhds (by linarith : 0 < d_right / 8))
    have hsuc_ev := (hψ_coord j.succ).eventually (Ioi_mem_nhds (by
      change (w : ℝ) + d_right / 2 < (sI j.succ : ℝ)
      linarith [min_le_right δw ((sI j.succ : ℝ) - (w : ℝ))]))
    have hcs_ev := (hψ_coord j.castSucc).eventually (Iio_mem_nhds (by
      have hle_w : (sI j.castSucc : ℝ) ≤ (w : ℝ) := hw1
      linarith : (sI j.castSucc : ℝ) < (w : ℝ) + d_right / 8))
    filter_upwards [hpow_ev, hsuc_ev, hcs_ev] with n hpow hsuc hcs
    let x : ℝ := max (w : ℝ) (t (ψ n) j.castSucc : ℝ)
    have hx_ge_w : (w : ℝ) ≤ x := le_max_left _ _
    have hx_ge_cs : (t (ψ n) j.castSucc : ℝ) ≤ x := le_max_right _ _
    have hx_lt : x < (w : ℝ) + d_right / 8 := max_lt (by linarith) hcs
    have hx_nn : 0 ≤ x := (w.2.1).trans hx_ge_w
    let m : ℕ := φ (ψ n)
    let k : ℕ := ⌈x * (2 : ℝ) ^ m⌉₊
    have hk_le_2m : k ≤ 2 ^ m := by
      refine Nat.ceil_le.mpr ?_
      have hx1 : x ≤ 1 := by
        have : (w : ℝ) + d_right / 8 ≤ (sI j.succ : ℝ) := by
          linarith [min_le_right δw ((sI j.succ : ℝ) - (w : ℝ))]
        exact (hx_lt.le.trans this).trans (sI j.succ).2.2
      calc x * (2 : ℝ) ^ m ≤ 1 * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_right hx1 (by positivity)
        _ = ((2 ^ m : ℕ) : ℝ) := by norm_num
    have hdx_ge : x ≤ (dyadicPt m k : ℝ) := by
      rw [dyadicPt_val_of_le hk_le_2m, le_div_iff₀ (by positivity)]; exact Nat.le_ceil _
    have hdx_lt : (dyadicPt m k : ℝ) < x + 1 / (2 : ℝ) ^ m := by
      rw [dyadicPt_val_of_le hk_le_2m, div_lt_iff₀ (by positivity)]
      have hceil :=
        Nat.ceil_lt_add_one (mul_nonneg hx_nn (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m))
      linarith [show (x + 1 / (2 : ℝ) ^ m) * (2 : ℝ) ^ m = x * (2 : ℝ) ^ m + 1 by field_simp]
    refine ⟨k, hk_le_2m, hx_ge_cs.trans hdx_ge, ?_, hx_ge_w.trans hdx_ge, ?_⟩
    · change (dyadicPt m k : ℝ) < (t (ψ n) j.succ : ℝ)
      linarith [show (1 : ℝ) / (2 : ℝ) ^ m < d_right / 8 from hpow]
    · linarith [show (1 : ℝ) / (2 : ℝ) ^ m < d_right / 8 from hpow,
        min_le_left δw ((sI j.succ : ℝ) - (w : ℝ))]
  obtain ⟨n, ⟨ku, hku2m, hku1, hku2, hkuw, hkuδ⟩, ⟨kv, hkv2m, hkv1, hkv2, hkvw, hkvδ⟩⟩ :=
    ((h_dyad u hu1 hu2 δu hδu).and (h_dyad v hv1 hv2 δv hδv)).exists
  have h1 := hdu_lt (dyadicPt (φ (ψ n)) ku) hkuw hkuδ
  have h2 := hdv_lt (dyadicPt (φ (ψ n)) kv) hkvw hkvδ
  have h3 := hosc (ψ n) j ku kv hku2m hkv2m hku1 hku2 hkv1 hkv2
  refine le_of_lt ?_
  calc |f u - f v|
      ≤ |f u - f (dyadicPt (φ (ψ n)) ku)| +
          |f (dyadicPt (φ (ψ n)) ku) - f (dyadicPt (φ (ψ n)) kv)| +
          |f (dyadicPt (φ (ψ n)) kv) - f v| := by
        linarith [abs_sub_le (f u) (f (dyadicPt (φ (ψ n)) ku)) (f v),
          abs_sub_le (f (dyadicPt (φ (ψ n)) ku)) (f (dyadicPt (φ (ψ n)) kv)) (f v)]
    _ < ε / 28 + 6 * (ε / 7) + ε / 28 := by rw [abs_sub_comm (f u)]; linarith
    _ = (13 / 14 : ℝ) * ε := by ring

private lemma exists_two_scale_dyadic_params {θ₀ θ₁ : ℝ}
    (hθ0 : 0 < θ₀) (hθ0_lt : θ₀ < 1 / 4) (hθ1 : 0 < θ₁) (hθ1_le : θ₁ ≤ θ₀) :
    ∃ M : ℕ, ∀ m ≥ M, ∃ (L₀ L₁ : ℕ),
      1 ≤ L₀ ∧ 2 ^ m < (⌈8 / θ₀⌉₊ + 1) * L₀ ∧ 2 * (L₀ : ℝ) / (2 : ℝ) ^ m ≤ θ₀ ∧
      1 ≤ L₁ ∧ 4 * L₁ < 2 ^ m ∧ θ₁ / 8 < (L₁ : ℝ) / (2 : ℝ) ^ m ∧
      2 * (L₁ : ℝ) / (2 : ℝ) ^ m ≤ θ₁ := by
  have hθ1_lt : θ₁ < 1 / 4 := hθ1_le.trans_lt hθ0_lt
  obtain ⟨M₀, hM₀⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop
      (16 / θ₁)).exists_forall_of_atTop
  refine ⟨max M₀ 4, fun m hm ↦ ?_⟩
  have h2m_gt1 : 16 / θ₁ < (2 : ℝ) ^ m := hM₀ m ((le_max_left M₀ 4).trans hm)
  have h2m_gt0 : 16 / θ₀ < (2 : ℝ) ^ m :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left (by norm_num) hθ1 hθ1_le) h2m_gt1
  let L₀ : ℕ := ⌊(θ₀ / 4) * (2 : ℝ) ^ m⌋₊
  let L₁ : ℕ := ⌊(θ₁ / 4) * (2 : ℝ) ^ m⌋₊
  have hL₀_ge : 4 ≤ L₀ := Nat.le_floor (by
    have := mul_lt_mul_of_pos_left h2m_gt0 (show 0 < θ₀ / 4 by positivity)
    have hcalc : (θ₀ / 4) * (16 / θ₀) = 4 := by field_simp [hθ0.ne']; ring
    linarith)
  have hL₁_ge : 4 ≤ L₁ := Nat.le_floor (by
    have := mul_lt_mul_of_pos_left h2m_gt1 (show 0 < θ₁ / 4 by positivity)
    have hcalc : (θ₁ / 4) * (16 / θ₁) = 4 := by field_simp [hθ1.ne']; ring
    linarith)
  have hL₀_le : (L₀ : ℝ) ≤ (θ₀ / 4) * (2 : ℝ) ^ m := Nat.floor_le (by positivity)
  have hL₀_gt : (θ₀ / 4) * (2 : ℝ) ^ m - 1 < (L₀ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((θ₀ / 4) * (2 : ℝ) ^ m)]
  have hL₁_le : (L₁ : ℝ) ≤ (θ₁ / 4) * (2 : ℝ) ^ m := Nat.floor_le (by positivity)
  have hL₁_gt : (θ₁ / 4) * (2 : ℝ) ^ m - 1 < (L₁ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((θ₁ / 4) * (2 : ℝ) ^ m)]
  refine ⟨L₀, L₁, by omega, ?_, ?_, by omega, ?_, ?_, ?_⟩
  · have hL₀_lb : (θ₀ / 8) * (2 : ℝ) ^ m < (L₀ : ℝ) := by
      have := mul_lt_mul_of_pos_left h2m_gt0 (show 0 < θ₀ / 8 by positivity)
      have hcalc : (θ₀ / 8) * (16 / θ₀) = 2 := by field_simp [hθ0.ne']; ring
      linarith
    have hC_lb : 8 / θ₀ < ((⌈8 / θ₀⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil (8 / θ₀)]
    have hmul : (2 : ℝ) ^ m < ((⌈8 / θ₀⌉₊ + 1 : ℕ) : ℝ) * (L₀ : ℝ) := by
      have h1 : (8 / θ₀) * ((θ₀ / 8) * (2 : ℝ) ^ m) = (2 : ℝ) ^ m := by field_simp [hθ0.ne']
      nlinarith [show 0 < (L₀ : ℝ) by positivity]
    exact_mod_cast hmul
  · rw [div_le_iff₀ (by positivity)]; linarith
  · have h4L₁ : 4 * (L₁ : ℝ) ≤ θ₁ * (2 : ℝ) ^ m := by linarith
    exact_mod_cast h4L₁.trans_lt (mul_lt_of_lt_one_left (by positivity) (by linarith))
  · rw [lt_div_iff₀ (by positivity)]
    have := mul_lt_mul_of_pos_left h2m_gt1 (show 0 < θ₁ / 8 by positivity)
    have hcalc : (θ₁ / 8) * (16 / θ₁) = 2 := by field_simp [hθ1.ne']; ring
    linarith
  · rw [div_le_iff₀ (by positivity)]; linarith

private lemma dyadicGridGood_compl_measureReal_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration I inferInstance} {X : Ω → SkorokhodD01}
    (hX_adapt : ∀ t : I, Measurable[ℱ t] (fun ω ↦ X ω t))
    {ε θ₀ θ₁ p₀ p₁ : ℝ} (hε : 0 < ε) {m L₀ L₁ : ℕ}
    (hL₀_pos : 1 ≤ L₀) (hL₀_K : 2 ^ m < (⌈8 / θ₀⌉₊ + 1) * L₀)
    (hL₀_ub : 2 * (L₀ : ℝ) / (2 : ℝ) ^ m ≤ θ₀)
    (hL₁_pos : 1 ≤ L₁) (hL₁_4 : 4 * L₁ < 2 ^ m)
    (hL₁_ub : 2 * (L₁ : ℝ) / (2 : ℝ) ^ m ≤ θ₁)
    (hp₀ : ∀ τ : Ω → I, IsFiniteStoppingTimeOn ℱ τ → ∀ (θ : ℝ) (hθ : 0 ≤ θ), θ ≤ θ₀ →
      P.real {ω | ε / 14 ≤ |X ω ⟨min 1 ((τ ω : ℝ) + θ),
        le_min zero_le_one (add_nonneg (τ ω).2.1 hθ), min_le_left _ _⟩ - X ω (τ ω)|} ≤ p₀)
    (hp₁ : ∀ τ : Ω → I, IsFiniteStoppingTimeOn ℱ τ → ∀ (θ : ℝ) (hθ : 0 ≤ θ), θ ≤ θ₁ →
      P.real {ω | ε / 14 ≤ |X ω ⟨min 1 ((τ ω : ℝ) + θ),
        le_min zero_le_one (add_nonneg (τ ω).2.1 hθ), min_le_left _ _⟩ - X ω (τ ω)|} ≤ p₁) :
    P.real {ω | DyadicGridGood m (2 * ⌈8 / θ₀⌉₊ + 2) L₁ (ε / 7) (X ω)}ᶜ ≤
      6 * p₀ + (3 * ((2 * ⌈8 / θ₀⌉₊ + 2 : ℕ) : ℝ) + 2) * p₁ := by
  let K : ℕ := 2 * ⌈8 / θ₀⌉₊ + 2
  let S_all : Set Ω := ⋂ k ∈ Finset.range K,
    {ω | hitNextBool m (ε / 7) (X ω) (hitSeqIdx m (ε / 7) (X ω) k) = true}
  let E_short0 (k : ℕ) : Set Ω :=
    {ω | hitNextBool m (ε / 7) (X ω) (hitSeqIdx m (ε / 7) (X ω) k) = true ∧
      hitSeqIdx m (ε / 7) (X ω) (k + 1) - hitSeqIdx m (ε / 7) (X ω) k ≤ L₀}
  let E_short1 (k : ℕ) : Set Ω :=
    {ω | hitNextBool m (ε / 7) (X ω) (hitSeqIdx m (ε / 7) (X ω) k) = true ∧
      hitSeqIdx m (ε / 7) (X ω) (k + 1) - hitSeqIdx m (ε / 7) (X ω) k ≤ L₁}
  let a₀ : ℕ := 2 ^ m - 2 * L₁
  let E_end : Set Ω := ⋃ s ∈ Finset.Icc a₀ (2 ^ m),
    {ω | ε / 7 ≤ |X ω (dyadicPt m s) - X ω (dyadicPt m a₀)|}
  have hsub_c : {ω | DyadicGridGood m K L₁ (ε / 7) (X ω)}ᶜ ⊆
      S_all ∪ ((⋃ k ∈ Finset.range K, E_short1 k) ∪ E_end) := by
    intro ω hω
    by_contra hnot
    have hnotS : ¬ ω ∈ S_all := fun h ↦ hnot (Or.inl h)
    have hnot1 : ∀ k < K, ω ∉ E_short1 k := fun k hk h ↦
      hnot (Or.inr (Or.inl (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, h⟩)))
    have hnot2 : ∀ s, a₀ ≤ s → s ≤ 2 ^ m →
        |X ω (dyadicPt m s) - X ω (dyadicPt m a₀)| < ε / 7 := fun s hs1 hs2 ↦ by
      by_contra! hle
      exact hnot (Or.inr (Or.inr (mem_iUnion₂.mpr ⟨s, Finset.mem_Icc.mpr ⟨hs1, hs2⟩, hle⟩)))
    simp only [S_all, mem_iInter, Finset.mem_range, not_forall, mem_ofPred_eq] at hnotS
    rcases hnotS with ⟨k₀, hk₀, hnot_true⟩
    exact hω ⟨⟨k₀, hk₀, Bool.eq_false_iff.mpr hnot_true⟩, hnot1, hnot2⟩
  have hS_all_meas : MeasurableSet S_all :=
    Finset.measurableSet_biInter _ fun k _ ↦ hitNextBool_measurableSet hX_adapt m (ε / 7) k
  have hE_short0_meas : ∀ k, MeasurableSet (E_short0 k) := fun k ↦
    hitStep_short_measurableSet hX_adapt m (ε / 7) k L₀
  have hS_prob : P.real S_all ≤ 6 * p₀ := by
    let C : ℕ := ⌈8 / θ₀⌉₊ + 1
    have hK_eq : K = 2 * C := by dsimp only [K, C]; omega
    have hpt_ind : ∀ ω, S_all.indicator (fun _ ↦ (C : ℝ)) ω ≤
        ∑ k ∈ Finset.range K, (E_short0 k).indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
      simp only [Set.indicator]; split_ifs with hω
      · let Big := (Finset.range K).filter fun k ↦
          L₀ < hitSeqIdx m (ε / 7) (X ω) (k + 1) - hitSeqIdx m (ε / 7) (X ω) k
        let Small := (Finset.range K).filter fun k ↦
          hitSeqIdx m (ε / 7) (X ω) (k + 1) - hitSeqIdx m (ε / 7) (X ω) k ≤ L₀
        have htele : ∑ k ∈ Finset.range K,
            (hitSeqIdx m (ε / 7) (X ω) (k + 1) - hitSeqIdx m (ε / 7) (X ω) k) =
            hitSeqIdx m (ε / 7) (X ω) K := by
          clear hω
          induction K with
          | zero => simp [hitSeqIdx]
          | succ n ih =>
            rw [Finset.sum_range_succ, ih]
            exact Nat.add_sub_of_le (hitSeqIdx_mono m (ε / 7) (X ω) (Nat.le_succ n))
        have hBig_le : Big.card * L₀ ≤ 2 ^ m :=
          (by simpa using Finset.sum_le_sum fun k (hk : k ∈ Big) ↦ (Finset.mem_filter.mp hk).2.le
            : Big.card * L₀ ≤ ∑ k ∈ Big,
                (hitSeqIdx m (ε / 7) (X ω) (k + 1) - hitSeqIdx m (ε / 7) (X ω) k)).trans
            ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
              (htele.le.trans (hitSeqIdx_le_two_pow m (ε / 7) (X ω) K)))
        have hBig_lt : Big.card < C := (Nat.mul_lt_mul_right hL₀_pos).mp (hBig_le.trans_lt hL₀_K)
        have hcard : Big.card + Small.card = K := by
          simpa [Big, Small, not_lt, Finset.card_range] using
            Finset.card_filter_add_card_filter_not (s := Finset.range K)
              (p := fun k ↦ L₀ < hitSeqIdx m (ε / 7) (X ω) (k + 1) - hitSeqIdx m (ε / 7) (X ω) k)
        have hSmall_ge : C ≤ Small.card := by omega
        refine (Nat.cast_le (α := ℝ).mpr hSmall_ge).trans ?_
        calc (Small.card : ℝ) = ∑ _ ∈ Small, (1 : ℝ) := by simp
          _ ≤ ∑ k ∈ Small, if ω ∈ E_short0 k then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun k hk ↦ by
              have hk' := Finset.mem_filter.mp hk
              have ht : hitNextBool m (ε / 7) (X ω) (hitSeqIdx m (ε / 7) (X ω) k) = true :=
                mem_iInter₂.mp hω k hk'.1
              rw [ite_eq_left ⟨ht, hk'.2⟩]
          _ ≤ ∑ k ∈ Finset.range K, if ω ∈ E_short0 k then (1 : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ by split_ifs <;> norm_num)
      · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    have hint := integral_mono ((integrable_const (C : ℝ) (μ := P)).indicator hS_all_meas)
      (integrable_finsetSum _ fun k _ ↦
        (integrable_const (1 : ℝ) (μ := P)).indicator (hE_short0_meas k))
      hpt_ind
    rw [integral_indicator hS_all_meas, setIntegral_const, smul_eq_mul, mul_comm,
      integral_finsetSum _ fun k _ ↦
        (integrable_const (1 : ℝ) (μ := P)).indicator (hE_short0_meas k)]
      at hint
    have hterm0 : ∀ k ∈ Finset.range K,
        ∫ ω, (E_short0 k).indicator (fun _ ↦ (1 : ℝ)) ω ∂P ≤ 3 * p₀ := fun k _ ↦ by
      rw [integral_indicator (hE_short0_meas k), setIntegral_const, smul_eq_mul, mul_one]
      exact hitStep_prob_le hX_adapt m L₀ hL₀_pos hL₀_ub
        (fun τ hτ θ hθ_0 hθ_le ↦ by
          simpa only [show (ε / 7) / 2 = ε / 14 by ring] using hp₀ τ hτ θ hθ_0 hθ_le) k
    have hC_bound : (C : ℝ) * P.real S_all ≤ (K : ℝ) * (3 * p₀) :=
      hint.trans ((Finset.sum_le_sum hterm0).trans_eq (by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
    have hC_pos : (0 : ℝ) < (C : ℝ) := by positivity
    have hK_real : (K : ℝ) = 2 * (C : ℝ) := by exact_mod_cast hK_eq
    rw [hK_real] at hC_bound; nlinarith
  have hE_short1 : ∀ k ∈ Finset.range K, P.real (E_short1 k) ≤ 3 * p₁ := fun k _ ↦
    hitStep_prob_le hX_adapt m L₁ hL₁_pos hL₁_ub
      (fun τ hτ θ hθ_0 hθ_le ↦ by
        simpa only [show (ε / 7) / 2 = ε / 14 by ring] using hp₁ τ hτ θ hθ_0 hθ_le) k
  have ha₀_le : a₀ ≤ 2 ^ m := Nat.sub_le _ _
  have hE_end : P.real E_end ≤ 2 * p₁ := by
    let τ₀ : Ω → I := fun _ ↦ dyadicPt m a₀
    let τ₁ : Ω → I := fun ω ↦ dyadicPt m (hitNextIdx m (ε / 7) (X ω) a₀)
    let θ_end : ℝ := 2 * (L₁ : ℝ) / (2 : ℝ) ^ m
    let A₁ : Set Ω := {ω | ε / 14 ≤ |X ω (clampShiftI (τ₀ ω) θ_end) - X ω (τ₀ ω)|}
    let A₂ : Set Ω := {ω | ε / 14 ≤ |X ω (clampShiftI (τ₁ ω) θ_end) - X ω (τ₁ ω)|}
    have hsum_end : (a₀ : ℝ) / (2 : ℝ) ^ m + θ_end = 1 := by
      have h1 : (a₀ : ℝ) + 2 * (L₁ : ℝ) = (2 : ℝ) ^ m := by
        dsimp only [a₀]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      dsimp only [θ_end]; rw [← add_div, h1, div_self (by positivity)]
    have hend_eq : ∀ ω, clampShiftI (τ₀ ω) θ_end = 1 := fun _ ↦ by
      ext1; change min 1 ((dyadicPt m a₀ : ℝ) + max 0 θ_end) = 1
      rw [max_eq_right (by positivity), dyadicPt_val_of_le ha₀_le, hsum_end, min_self]
    have hsub_end : E_end ⊆ A₁ ∪ A₂ := fun ω hω ↦ by
      simp only [E_end, mem_iUnion, Finset.mem_Icc, mem_ofPred_eq] at hω
      rcases hω with ⟨s, ⟨hs1, hs2⟩, hdiff⟩
      have hb : hitNextBool m (ε / 7) (X ω) a₀ = true := by
        rcases eq_or_lt_of_le hs1 with rfl | hlt
        · rw [sub_self, abs_zero] at hdiff; linarith
        · exact hitNextBool_eq_true_iff.mpr ⟨s, Finset.mem_Ioc.mpr ⟨hlt, hs2⟩, hdiff⟩
      have hhit := hitNextIdx_lt_imp_abs hb
      have hτ₁_1 : clampShiftI (τ₁ ω) θ_end = 1 := by
        ext1; change min 1 ((dyadicPt m (hitNextIdx m (ε / 7) (X ω) a₀) : ℝ) + max 0 θ_end) = 1
        rw [max_eq_right (by positivity)]
        refine min_eq_left ?_
        have hge : (a₀ : ℝ) / (2 : ℝ) ^ m ≤ (dyadicPt m (hitNextIdx m (ε / 7) (X ω) a₀) : ℝ) :=
          (dyadicPt_val_of_le ha₀_le) ▸ dyadicPt_mono hhit.1.le
        linarith
      have htri : ε / 7 ≤ |X ω 1 - X ω (dyadicPt m a₀)| + |X ω 1 - X ω (τ₁ ω)| := by
        calc ε / 7 ≤ |X ω (τ₁ ω) - X ω (dyadicPt m a₀)| := hhit.2.2
          _ ≤ |X ω (τ₁ ω) - X ω 1| + |X ω 1 - X ω (dyadicPt m a₀)| := abs_sub_le _ _ _
          _ = |X ω 1 - X ω (dyadicPt m a₀)| + |X ω 1 - X ω (τ₁ ω)| := by
              rw [abs_sub_comm (X ω (τ₁ ω)), add_comm]
      by_cases h1 : ε / 14 ≤ |X ω 1 - X ω (dyadicPt m a₀)|
      · left; simpa [A₁, τ₀, hend_eq ω] using h1
      · right; simpa [A₂, hτ₁_1] using (by linarith : ε / 14 ≤ |X ω 1 - X ω (τ₁ ω)|)
    have hθ_nn : 0 ≤ θ_end := by positivity
    have hA₁_le : P.real A₁ ≤ p₁ := by
      dsimp only [A₁]
      simp_rw [clampShiftI_eq hθ_nn]
      exact hp₁ τ₀ (isFiniteStoppingTimeOn_const ℱ _) θ_end hθ_nn hL₁_ub
    have hA₂_le : P.real A₂ ≤ p₁ := by
      dsimp only [A₂]
      simp_rw [clampShiftI_eq hθ_nn]
      exact hp₁ τ₁ (firstExceedAfter_isFiniteStoppingTimeOn hX_adapt m a₀ ha₀_le (ε / 7))
        θ_end hθ_nn hL₁_ub
    calc P.real E_end ≤ P.real (A₁ ∪ A₂) := measureReal_mono hsub_end
      _ ≤ P.real A₁ + P.real A₂ := measureReal_union_le _ _
      _ ≤ p₁ + p₁ := add_le_add hA₁_le hA₂_le
      _ = 2 * p₁ := by ring
  calc P.real {ω | DyadicGridGood m K L₁ (ε / 7) (X ω)}ᶜ
      ≤ P.real (S_all ∪ ((⋃ k ∈ Finset.range K, E_short1 k) ∪ E_end)) :=
        measureReal_mono hsub_c
    _ ≤ P.real S_all + (P.real (⋃ k ∈ Finset.range K, E_short1 k) + P.real E_end) :=
        (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
    _ ≤ 6 * p₀ + ((∑ k ∈ Finset.range K, P.real (E_short1 k)) + 2 * p₁) :=
        add_le_add hS_prob (add_le_add (measureReal_biUnion_finset_le _ _) hE_end)
    _ ≤ 6 * p₀ + ((∑ _ ∈ Finset.range K, 3 * p₁) + 2 * p₁) :=
        add_le_add le_rfl (add_le_add (Finset.sum_le_sum hE_short1) le_rfl)
    _ = 6 * p₀ + (3 * (K : ℝ) + 2) * p₁ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **Aldous' two-scale dyadic step-modulus tail estimate on $\mathcal{D}[0, 1]$**:
given an adapted process $X : \Omega \to \mathcal{D}[0, 1]$, a coarse scale $0 < \theta_0 < 1/4$
with stopping-time modulus bound $p_0$, and a fine scale $0 < \theta_1 \le \theta_0$ with
stopping-time modulus bound $p_1$, setting $K = 2 \lceil 8 / \theta_0 \rceil + 2$ yields
$\mathbb{P}(w'(X, \theta_1 / 16) \ge \varepsilon) \le 6 p_0 + (3 K + 2) p_1$. -/
theorem measureReal_skorokhodStepModulus_le_of_aldous_two_scale
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration I inferInstance} {X : Ω → SkorokhodD01}
    (hX_adapt : ∀ t : I, Measurable[ℱ t] (fun ω ↦ X ω t))
    {ε θ₀ θ₁ p₀ p₁ : ℝ} (hε : 0 < ε) (hθ0 : 0 < θ₀) (hθ0_lt : θ₀ < 1 / 4)
    (hθ1 : 0 < θ₁) (hθ1_le : θ₁ ≤ θ₀)
    (hp₀ : ∀ τ : Ω → I, IsFiniteStoppingTimeOn ℱ τ → ∀ (θ : ℝ) (hθ : 0 ≤ θ), θ ≤ θ₀ →
      P.real {ω | ε / 14 ≤ |X ω ⟨min 1 ((τ ω : ℝ) + θ),
        le_min zero_le_one (add_nonneg (τ ω).2.1 hθ), min_le_left _ _⟩ - X ω (τ ω)|} ≤ p₀)
    (hp₁ : ∀ τ : Ω → I, IsFiniteStoppingTimeOn ℱ τ → ∀ (θ : ℝ) (hθ : 0 ≤ θ), θ ≤ θ₁ →
      P.real {ω | ε / 14 ≤ |X ω ⟨min 1 ((τ ω : ℝ) + θ),
        le_min zero_le_one (add_nonneg (τ ω).2.1 hθ), min_le_left _ _⟩ - X ω (τ ω)|} ≤ p₁) :
    P.real {ω | ε ≤ skorokhodStepModulus (X ω) (θ₁ / 16)} ≤
      6 * p₀ + (3 * ((2 * ⌈8 / θ₀⌉₊ + 2 : ℕ) : ℝ) + 2) * p₁ := by
  let K : ℕ := 2 * ⌈8 / θ₀⌉₊ + 2
  obtain ⟨M, hm_prop⟩ := exists_two_scale_dyadic_params hθ0 hθ0_lt hθ1 hθ1_le
  choose L₀_fn L₁_fn hL₀_pos hL₀_K hL₀_ub hL₁_pos hL₁_4 hL₁_lb hL₁_ub using hm_prop
  let good : ℕ → Set Ω := fun m ↦
    if hm : M ≤ m then {ω | DyadicGridGood m K (L₁_fn m hm) (ε / 7) (X ω)} else Set.univ
  have hgood_prob : ∀ m ≥ M, P.real (good m)ᶜ ≤ 6 * p₀ + (3 * (K : ℝ) + 2) * p₁ := fun m hm ↦ by
    dsimp only [good]; rw [dite_eq_left hm]
    exact dyadicGridGood_compl_measureReal_le hX_adapt hε (hL₀_pos m hm) (hL₀_K m hm)
      (hL₀_ub m hm) (hL₁_pos m hm) (hL₁_4 m hm) (hL₁_ub m hm) hp₀ hp₁
  let Ginf : Set Ω := ⋂ n : ℕ, ⋃ m ≥ n, good m
  have hGinf_sub : Ginf ⊆ {ω | skorokhodStepModulus (X ω) (θ₁ / 16) ≤ (13 / 14 : ℝ) * ε} := by
    intro ω hω
    have hio_good : ∃ᶠ m in atTop, ∃ hm : M ≤ m,
        DyadicGridGood m K (L₁_fn m hm) (ε / 7) (X ω) := by
      rw [Filter.frequently_atTop]
      intro N
      rcases mem_iUnion.mp (mem_iInter.mp hω (max N M)) with ⟨m, hm⟩
      rcases mem_iUnion.mp hm with ⟨hm_ge, hgood_m⟩
      have hmM : M ≤ m := (le_max_right N M).trans hm_ge
      exact ⟨m, (le_max_left N M).trans hm_ge, hmM, by simpa [good, hmM] using hgood_m⟩
    rw [show θ₁ / 16 = (θ₁ / 8) / 2 by ring]
    refine exists_stepModulus_le_of_dyadicGridGood_io hε (by positivity : 0 < θ₁ / 8)
      K (hio_good.mono fun m ⟨hmM, hgm⟩ ↦ ?_)
    rcases dyadicGridGood_imp_partition (by positivity : 0 < ε / 7) (hL₁_pos m hmM) (hL₁_4 m hmM)
      hgm with ⟨p, t, hpK, ht0, ht1, hgap, hosc⟩
    exact ⟨p, t, hpK, ht0, ht1, fun j ↦ (hL₁_lb m hmM).trans (hgap j), hosc⟩
  have hsub_compl : {ω | ε ≤ skorokhodStepModulus (X ω) (θ₁ / 16)} ⊆ Ginfᶜ := fun ω hω hG ↦ by
    have h1 : skorokhodStepModulus (X ω) (θ₁ / 16) ≤ (13 / 14 : ℝ) * ε := hGinf_sub hG
    have h2 : ε ≤ skorokhodStepModulus (X ω) (θ₁ / 16) := hω
    linarith
  have hGinf_c_eq : Ginfᶜ = ⋃ n : ℕ, ⋂ m ≥ n, (good m)ᶜ := by
    simp only [Ginf, Set.compl_iInter, Set.compl_iUnion]
  have hmono_U : Monotone fun n : ℕ ↦ ⋂ m ≥ n, (good m)ᶜ := fun a b hab ↦
    Set.iInter₂_mono' fun m hm ↦ ⟨m, hab.trans hm, Subset.rfl⟩
  have hlim_U : Tendsto (fun n : ℕ ↦ P (⋂ m ≥ n, (good m)ᶜ)) atTop (𝓝 (P Ginfᶜ)) := by
    rw [hGinf_c_eq]; exact tendsto_measure_iUnion_atTop hmono_U
  have hlim_real : Tendsto (fun n : ℕ ↦ P.real (⋂ m ≥ n, (good m)ᶜ)) atTop (𝓝 (P.real Ginfᶜ)) :=
    ((ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto).comp hlim_U
  have hle_const : ∀ n ≥ M, P.real (⋂ m ≥ n, (good m)ᶜ) ≤ 6 * p₀ + (3 * (K : ℝ) + 2) * p₁ :=
    fun n hn ↦ (measureReal_mono (fun _ hx ↦ mem_iInter₂.mp hx n le_rfl)).trans (hgood_prob n hn)
  exact (measureReal_mono hsub_compl).trans
    (le_of_tendsto hlim_real (eventually_atTop.mpr ⟨M, hle_const⟩))

/-- **Aldous' tightness criterion on $\mathcal{D}[0, 1]$ (finite-range stopping-time version)**:
a family of adapted processes `X i : Ω i → SkorokhodD01` ($i \in \iota$) induces a tight family of
laws on `SkorokhodD01` whenever:
1. the uniform supremum `supAbsFunctional (X i)` is uniformly tight, and
2. for every $\varepsilon > 0$ and $\eta > 0$ there exists $\delta > 0$ such that for all
   $i \in \iota$, every finite-range stopping time $\tau : \Omega_i \to [0, 1]$, and every
   $0 \le \theta \le \delta$,
   $\mathbb{P}_i(|X_i(\min(1, \tau + \theta)) - X_i(\tau)| \ge \varepsilon) \le \eta$. -/
theorem isTightMeasureSet_skorokhodD01_of_aldous_finite
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {ℱ : (i : ι) → Filtration I inferInstance}
    {X : (i : ι) → Ω i → SkorokhodD01}
    (hX : ∀ i, Measurable (X i))
    (hX_adapt : ∀ i (t : I), Measurable[ℱ i t] (fun ω ↦ X i ω t))
    (hsup : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 ≤ M ∧
      ∀ i, P i {ω | M < supAbsFunctional (X i ω)} ≤ η)
    (hald : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ i (τ : Ω i → I), IsFiniteStoppingTimeOn (ℱ i) τ → ∀ (θ : ℝ) (hθ : 0 ≤ θ), θ ≤ δ →
        (P i).real {ω | ε ≤ |X i ω ⟨min 1 ((τ ω : ℝ) + θ),
          le_min zero_le_one (add_nonneg (τ ω).2.1 hθ), min_le_left _ _⟩ - X i ω (τ ω)|} ≤ η) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i)) := by
  refine isTightMeasureSet_skorokhodD01_of_modulus (fun η hη ↦ ?_) (fun ε hε η hη ↦ ?_)
  · rcases hsup η hη with ⟨M, hM, hMi⟩
    refine ⟨M, hM, ?_⟩
    rintro _ ⟨i, rfl⟩
    change ((P i).map (X i)) (supAbsFunctional ⁻¹' Ioi M) ≤ η
    rw [Measure.map_apply (hX i) (isOpen_Ioi.preimage continuous_supAbsFunctional).measurableSet]
    exact hMi i
  · by_cases hη_top : η = ⊤
    · subst hη_top; exact ⟨1 / 2, by norm_num, by norm_num, fun _ _ ↦ le_top⟩
    have hη_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
    let p₀ : ℝ := η.toReal / 12
    rcases hald (ε / 14) (by positivity) p₀ (by positivity) with ⟨δ₀, hδ₀, hδ₀_le⟩
    let θ₀ : ℝ := min (1 / 8) δ₀
    have hθ₀_pos : 0 < θ₀ := lt_min (by norm_num) hδ₀
    have hθ₀_lt : θ₀ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
    let K : ℕ := 2 * ⌈8 / θ₀⌉₊ + 2
    let C₁ : ℝ := 3 * (K : ℝ) + 2
    let p₁ : ℝ := η.toReal / (2 * C₁)
    rcases hald (ε / 14) (by positivity) p₁ (by positivity) with ⟨δ₁, hδ₁, hδ₁_le⟩
    let θ₁ : ℝ := min θ₀ δ₁
    have hθ₁_pos : 0 < θ₁ := lt_min hθ₀_pos hδ₁
    have hθ₁_le : θ₁ ≤ θ₀ := min_le_left _ _
    refine ⟨θ₁ / 16, by positivity, by linarith [hθ₁_le.trans_lt hθ₀_lt], ?_⟩
    rintro _ ⟨i, rfl⟩
    have hmeas_step : MeasurableSet {f : SkorokhodD01 | ε ≤ skorokhodStepModulus f (θ₁ / 16)} :=
      (isClosed_skorokhodStepModulus_ge (by linarith [hθ₁_le.trans_lt hθ₀_lt]) ε).measurableSet
    rw [Measure.map_apply (hX i) hmeas_step,
      ← ENNReal.ofReal_toReal (measure_ne_top (P i) _), ← ENNReal.ofReal_toReal hη_top]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Measure.real_def]
    have hbound := measureReal_skorokhodStepModulus_le_of_aldous_two_scale (P := P i) (hX_adapt i)
      hε hθ₀_pos hθ₀_lt hθ₁_pos hθ₁_le
      (fun τ hτ θ hθ0 hθle ↦ hδ₀_le i τ hτ θ hθ0 (hθle.trans (min_le_right _ _)))
      (fun τ hτ θ hθ0 hθle ↦ hδ₁_le i τ hτ θ hθ0 (hθle.trans (min_le_right _ _)))
    refine hbound.trans ?_
    have h1 : 6 * p₀ = η.toReal / 2 := by dsimp only [p₀]; ring
    have h2 : (3 * ((K : ℝ)) + 2) * p₁ = η.toReal / 2 := by
      dsimp only [p₁, C₁]; field_simp [show (3 * (K : ℝ) + 2 : ℝ) ≠ 0 by positivity]
    dsimp only [K] at h2
    linarith

/-- **Aldous' tightness criterion on $\mathcal{D}[0, 1]$ (general bounded stopping-time version)**:
the same tightness conclusion when the stopping-time increment bound holds for all stopping times
taking values in $[0, 1]$. -/
theorem isTightMeasureSet_skorokhodD01_of_aldous
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {ℱ : (i : ι) → Filtration I inferInstance}
    {X : (i : ι) → Ω i → SkorokhodD01}
    (hX : ∀ i, Measurable (X i))
    (hX_adapt : ∀ i (t : I), Measurable[ℱ i t] (fun ω ↦ X i ω t))
    (hsup : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 ≤ M ∧
      ∀ i, P i {ω | M < supAbsFunctional (X i ω)} ≤ η)
    (hald : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ i (τ : Ω i → I), IsStoppingTime (ℱ i) (fun ω ↦ (τ ω : WithTop I)) →
        ∀ (θ : ℝ) (hθ : 0 ≤ θ), θ ≤ δ →
        (P i).real {ω | ε ≤ |X i ω ⟨min 1 ((τ ω : ℝ) + θ),
          le_min zero_le_one (add_nonneg (τ ω).2.1 hθ), min_le_left _ _⟩ - X i ω (τ ω)|} ≤ η) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i)) :=
  isTightMeasureSet_skorokhodD01_of_aldous_finite hX hX_adapt hsup
    fun ε hε η hη ↦ let ⟨δ, hδ, h⟩ := hald ε hε η hη
      ⟨δ, hδ, fun i τ hτ θ hθ0 hθle ↦ h i τ hτ.isStoppingTime θ hθ0 hθle⟩

/-- **Aldous' tightness criterion on $\mathcal{D}[0, 1]$ (natural-filtration version)**:
specialization of `isTightMeasureSet_skorokhodD01_of_aldous_finite` to the canonical filtration
`naturalFiltrationD01 (X i) (hX i)`. -/
theorem isTightMeasureSet_skorokhodD01_of_aldous_natural
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {X : (i : ι) → Ω i → SkorokhodD01}
    (hX : ∀ i, Measurable (X i))
    (hsup : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 ≤ M ∧
      ∀ i, P i {ω | M < supAbsFunctional (X i ω)} ≤ η)
    (hald : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ i (τ : Ω i → I), IsFiniteStoppingTimeOn (naturalFiltrationD01 (X i) (hX i)) τ →
        ∀ (θ : ℝ) (hθ : 0 ≤ θ), θ ≤ δ →
        (P i).real {ω | ε ≤ |X i ω ⟨min 1 ((τ ω : ℝ) + θ),
          le_min zero_le_one (add_nonneg (τ ω).2.1 hθ), min_le_left _ _⟩ - X i ω (τ ω)|} ≤ η) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i)) :=
  isTightMeasureSet_skorokhodD01_of_aldous_finite hX
    (fun i t ↦ adapted_naturalFiltrationD01 (X i) (hX i) t) hsup hald

end AldousD01

end ProbabilityTheory
