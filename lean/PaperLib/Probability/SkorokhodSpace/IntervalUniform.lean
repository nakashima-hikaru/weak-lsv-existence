module

public import PaperLib.Probability.SkorokhodSpace.Cylindrical
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# The Compact-Interval Skorokhod Space $D([0, T], E)$ and its $J_1$ Uniformity

Develops the general compact-interval Skorokhod space $D([0, T], E)$
(`ProbabilityTheory.SkorokhodIcc T E`) for an arbitrary horizon $T \in \mathbb{R}$ and a general
topological or uniform state space $E$, equipped with its Skorokhod $J_1$ uniformity, Borel
$\sigma$-algebra, uniform pushforwards, strong-dual evaluation pushforward, and the uniform/metric
homeomorphism `skorokhodIccEquivD01` between $D([0, T], \mathbb{R})$ ($T > 0$) and
$\mathcal{D}[0, 1]$ (`ProbabilityTheory.SkorokhodD01`), transferring second-countability,
coincidence of Borel and cylindrical $\sigma$-algebras, and finite-dimensional uniqueness of
probability measures.

## Main declarations

- **Carrier and algebraic structure**: `ProbabilityTheory.SkorokhodIcc`,
  `ProbabilityTheory.SkorokhodIcc.const`, `ProbabilityTheory.SkorokhodIcc.ofContinuous`,
  `ProbabilityTheory.SkorokhodIcc.map`, `ProbabilityTheory.SkorokhodIcc.instNontrivial`,
  `ProbabilityTheory.SkorokhodIcc.exists_not_continuous`,
  `ProbabilityTheory.SkorokhodIcc.instAddCommGroup`, `ProbabilityTheory.SkorokhodIcc.instModule`.
- **Time changes and general $J_1$ uniformity**: `ProbabilityTheory.SkorokhodIcc.TimeChange`,
  `ProbabilityTheory.SkorokhodIcc.timeDistortion`,
  `ProbabilityTheory.SkorokhodIcc.skorokhodEntourage`,
  `ProbabilityTheory.SkorokhodIcc.instUniformSpace`,
  `ProbabilityTheory.SkorokhodIcc.uniformity_hasBasis`,
  `ProbabilityTheory.SkorokhodIcc.nhds_hasBasis`,
  `ProbabilityTheory.SkorokhodIcc.instMeasurableSpace`,
  `ProbabilityTheory.SkorokhodIcc.instBorelSpace`,
  `ProbabilityTheory.SkorokhodIcc.uniformContinuous_map`,
  `ProbabilityTheory.SkorokhodIcc.continuous_map_of_uniformContinuous`,
  `ProbabilityTheory.SkorokhodIcc.uniformContinuous_ofContinuous`,
  `ProbabilityTheory.SkorokhodIcc.continuous_ofContinuous`,
  `ProbabilityTheory.SkorokhodIcc.evalDual`,
  `ProbabilityTheory.SkorokhodIcc.uniformContinuous_evalDual`,
  `ProbabilityTheory.SkorokhodIcc.continuous_evalDual`.
- **Rescaling equivalence with $\mathcal{D}[0, 1]$ and Borel/cylindrical theory**:
  `ProbabilityTheory.skorokhodIccUniformEquivD01`, `ProbabilityTheory.skorokhodIccEquivD01`,
  `ProbabilityTheory.SkorokhodIcc.secondCountableTopology`,
  `ProbabilityTheory.SkorokhodIcc.metrizableSpace`,
  `ProbabilityTheory.SkorokhodIcc.measurable_eval`,
  `ProbabilityTheory.SkorokhodIcc.cylindricalMeasurableSpace`,
  `ProbabilityTheory.SkorokhodIcc.borel_eq_cylindricalMeasurableSpace`,
  `ProbabilityTheory.SkorokhodIcc.measure_eq_of_cylindrical`,
  `ProbabilityTheory.SkorokhodIcc.measure_eq_of_fin_eval`,
  `ProbabilityTheory.SkorokhodIcc.measure_eq_of_map_eval`.
-/

@[expose] public section

open Filter Set MeasureTheory TopologicalSpace
open scoped NNReal ENNReal Topology Uniformity unitInterval

namespace ProbabilityTheory

/-! ### Part 1: Carrier and Algebraic Structure of $D([0, T], E)$ -/

/-- The compact-interval Skorokhod space $D([0, T], E)$ of càdlàg paths $[0, T] \to E$. -/
structure SkorokhodIcc (T : ℝ) (E : Type*) [TopologicalSpace E] where
  /-- The underlying càdlàg function $[0, T] \to E$. -/
  toFun : Icc (0 : ℝ) T → E
  /-- Proof that the path is càdlàg on $[0, T]$. -/
  isCadlag' : IsCadlag toFun

namespace SkorokhodIcc

section BasicAPI

variable {T : ℝ} {E F G : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]

/-- Coercion of `SkorokhodIcc T E` to functions `Set.Icc (0 : ℝ) T → E`. -/
instance instFunLike : FunLike (SkorokhodIcc T E) (Icc (0 : ℝ) T) E where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] lemma toFun_eq_coe (f : SkorokhodIcc T E) : f.toFun = f := rfl

@[simp, grind =]
lemma coe_mk (f : Icc (0 : ℝ) T → E) (hf : IsCadlag f) :
    ⇑(⟨f, hf⟩ : SkorokhodIcc T E) = f := rfl

@[simp, grind =]
lemma mk_apply (f : Icc (0 : ℝ) T → E) (hf : IsCadlag f) (t : Icc (0 : ℝ) T) :
    (⟨f, hf⟩ : SkorokhodIcc T E) t = f t := rfl

/-- Two elements of `SkorokhodIcc T E` are equal if they agree pointwise on $[0, T]$. -/
@[ext]
lemma ext {f g : SkorokhodIcc T E} (h : ∀ t : Icc (0 : ℝ) T, f t = g t) : f = g :=
  DFunLike.ext f g h

/-- Every element of `SkorokhodIcc T E` satisfies `IsCadlag`. -/
lemma isCadlag (f : SkorokhodIcc T E) : IsCadlag f := f.isCadlag'

/-- Every element of `SkorokhodIcc T E` is right-continuous. -/
lemma isRightContinuous (f : SkorokhodIcc T E) : IsRightContinuous f :=
  f.isCadlag.isRightContinuous

/-- Constant càdlàg path equal to `c` everywhere on $[0, T]$. -/
def const (c : E) : SkorokhodIcc T E := ⟨fun _ ↦ c, IsCadlag.const⟩

@[simp, grind =]
lemma const_apply (c : E) (t : Icc (0 : ℝ) T) : const c t = c := rfl

/-- `SkorokhodIcc T E` is inhabited by the constant path at `default` whenever `E` is inhabited. -/
instance instInhabited [Inhabited E] : Inhabited (SkorokhodIcc T E) := ⟨const default⟩

/-- When $0 \le T$ and $E$ is nontrivial, `SkorokhodIcc T E` is nontrivial (via constant paths). -/
lemma nontrivial_of_nonneg (hT : 0 ≤ T) [Nontrivial E] : Nontrivial (SkorokhodIcc T E) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  exact ⟨⟨const x, const y, fun h ↦ hxy (DFunLike.congr_fun h ⟨0, le_rfl, hT⟩)⟩⟩

instance instNontrivial [Fact (0 ≤ T)] [Nontrivial E] : Nontrivial (SkorokhodIcc T E) :=
  nontrivial_of_nonneg Fact.out

/-- Canonical inclusion of continuous paths $C([0, T], E)$ into `SkorokhodIcc T E`. -/
def ofContinuous (f : C(Icc (0 : ℝ) T, E)) : SkorokhodIcc T E := ⟨f, f.continuous.isCadlag⟩

@[simp, grind =]
lemma ofContinuous_apply (f : C(Icc (0 : ℝ) T, E)) (t : Icc (0 : ℝ) T) :
    ofContinuous f t = f t := rfl

lemma coe_ofContinuous (f : C(Icc (0 : ℝ) T, E)) : ⇑(ofContinuous f) = ⇑f := rfl

/-- Non-surjectivity witness: for every $T > 0$, `SkorokhodIcc T ℝ` strictly contains
$C([0, T], \mathbb{R})$ via the step indicator $\mathbf{1}_{[T / 2, T]}$. -/
theorem exists_not_continuous {T : ℝ} (hT : 0 < T) :
    ∃ x : SkorokhodIcc T ℝ, ¬ Continuous x := by
  let g : Icc (0 : ℝ) T → ℝ := fun t ↦ if T / 2 ≤ (t : ℝ) then 1 else 0
  have hg : IsCadlag g := by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · change Tendsto g (𝓝[>] t) (𝓝 (g t))
      dsimp only [g]
      by_cases ht : T / 2 ≤ (t : ℝ)
      · simp only [ht, ↓reduceIte]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [ite_eq_left (ht.trans (show (t : ℝ) < (s : ℝ) from hs).le)]
      · simp only [ht, ↓reduceIte]
        have hopen : IsOpen {s : Icc (0 : ℝ) T | (s : ℝ) < T / 2} :=
          isOpen_lt continuous_subtype_val continuous_const
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (not_le.mp ht))] with s hs
        rw [ite_eq_right (not_le_of_gt hs)]
    · by_cases ht : T / 2 < (t : ℝ)
      · have hopen : IsOpen {s : Icc (0 : ℝ) T | T / 2 < (s : ℝ)} :=
          isOpen_lt continuous_const continuous_subtype_val
        refine ⟨1, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ht)] with s hs
        dsimp only [g]; rw [ite_eq_left hs.le]
      · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        dsimp only [g]
        rw [ite_eq_right (not_le_of_gt ((show (s : ℝ) < (t : ℝ) from hs).trans_le (not_lt.mp ht)))]
  refine ⟨⟨g, hg⟩, fun hc ↦ ?_⟩
  let t0 : Icc (0 : ℝ) T := ⟨T / 2, by linarith, by linarith⟩
  rcases Metric.continuousAt_iff.mp (hc.continuousAt (x := t0)) (1 / 2) (by norm_num) with
    ⟨δ, hδ, hδ_lt⟩
  have hpos : 0 < min (δ / 2) (T / 4) := lt_min (half_pos hδ) (by linarith)
  let s : Icc (0 : ℝ) T := ⟨T / 2 - min (δ / 2) (T / 4),
    ⟨by linarith [min_le_right (δ / 2) (T / 4)], by linarith⟩⟩
  have hds : dist s t0 < δ := by
    change |(s : ℝ) - T / 2| < δ
    rw [show (s : ℝ) - T / 2 = -min (δ / 2) (T / 4) by simp [s], abs_neg, abs_of_pos hpos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hval := hδ_lt hds
  have hs_lt : ¬ T / 2 ≤ (s : ℝ) := not_le.mpr (sub_lt_self (T / 2) hpos)
  simp only [mk_apply, g, Real.dist_eq, t0, hs_lt, le_refl, ↓reduceIte, zero_sub, abs_neg,
    abs_one] at hval
  norm_num at hval

/-- Pushforward of a càdlàg path on $[0, T]$ along a continuous map $g : E \to F$. -/
def map (g : E → F) (hg : Continuous g) (f : SkorokhodIcc T E) : SkorokhodIcc T F :=
  ⟨g ∘ f, f.isCadlag.continuous_comp hg⟩

@[simp, grind =]
lemma map_apply (g : E → F) (hg : Continuous g) (f : SkorokhodIcc T E) (t : Icc (0 : ℝ) T) :
    f.map g hg t = g (f t) := rfl

@[simp]
lemma map_id (f : SkorokhodIcc T E) : f.map id continuous_id = f := rfl

lemma map_comp (h : F → G) (hh : Continuous h) (g : E → F) (hg : Continuous g)
    (f : SkorokhodIcc T E) : (f.map g hg).map h hh = f.map (h ∘ g) (hh.comp hg) := rfl

/-- Pointwise zero element of `SkorokhodIcc T E`. -/
instance instZero [Zero E] : Zero (SkorokhodIcc T E) := ⟨const 0⟩

@[simp, grind =]
lemma zero_apply [Zero E] (t : Icc (0 : ℝ) T) : (0 : SkorokhodIcc T E) t = 0 := rfl

/-- Pointwise addition on `SkorokhodIcc T E` when addition on `E` is continuous. -/
instance instAdd [Add E] [ContinuousAdd E] : Add (SkorokhodIcc T E) :=
  ⟨fun f g ↦ ⟨fun t ↦ f t + g t, f.isCadlag.add g.isCadlag⟩⟩

@[simp, grind =]
lemma add_apply [Add E] [ContinuousAdd E] (f g : SkorokhodIcc T E) (t : Icc (0 : ℝ) T) :
    (f + g) t = f t + g t := rfl

/-- Pointwise negation on `SkorokhodIcc T E` when negation on `E` is continuous. -/
instance instNeg [Neg E] [ContinuousNeg E] : Neg (SkorokhodIcc T E) :=
  ⟨fun f ↦ ⟨fun t ↦ -f t, f.isCadlag.continuous_comp continuous_neg⟩⟩

@[simp, grind =]
lemma neg_apply [Neg E] [ContinuousNeg E] (f : SkorokhodIcc T E) (t : Icc (0 : ℝ) T) :
    (-f) t = -f t := rfl

/-- Pointwise subtraction on `SkorokhodIcc T E` when subtraction on `E` is continuous. -/
instance instSub [Sub E] [ContinuousSub E] : Sub (SkorokhodIcc T E) :=
  ⟨fun f g ↦ ⟨fun t ↦ f t - g t, f.isCadlag.sub g.isCadlag⟩⟩

@[simp, grind =]
lemma sub_apply [Sub E] [ContinuousSub E] (f g : SkorokhodIcc T E) (t : Icc (0 : ℝ) T) :
    (f - g) t = f t - g t := rfl

/-- Pointwise scalar multiplication on `SkorokhodIcc T E` for a continuous scalar action. -/
instance instSMul {R : Type*} [SMul R E] [ContinuousConstSMul R E] :
    SMul R (SkorokhodIcc T E) :=
  ⟨fun c f ↦ ⟨fun t ↦ c • f t, f.isCadlag.const_smul c⟩⟩

@[simp, grind =]
lemma smul_apply {R : Type*} [SMul R E] [ContinuousConstSMul R E]
    (c : R) (f : SkorokhodIcc T E) (t : Icc (0 : ℝ) T) : (c • f) t = c • f t := rfl

/-- Pointwise additive commutative monoid structure on `SkorokhodIcc T E`. -/
instance instAddCommMonoid [AddCommMonoid E] [ContinuousAdd E] :
    AddCommMonoid (SkorokhodIcc T E) :=
  DFunLike.coe_injective.addCommMonoid _ rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise additive commutative group structure on `SkorokhodIcc T E`. -/
instance instAddCommGroup [AddCommGroup E] [IsTopologicalAddGroup E] :
    AddCommGroup (SkorokhodIcc T E) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise `R`-module structure on `SkorokhodIcc T E`. -/
instance instModule {R : Type*} [Semiring R] [AddCommMonoid E]
    [ContinuousAdd E] [Module R E] [ContinuousConstSMul R E] :
    Module R (SkorokhodIcc T E) :=
  DFunLike.coe_injective.module R ⟨⟨_, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

end BasicAPI

/-! ### Part 2: Time Changes and General $J_1$ Uniformity on $D([0, T], E)$ -/

/-- The group of time changes on $[0, T]$: order-preserving bijections
$\gamma : [0, T] \simeq_o [0, T]$. On a connected compact interval $[0, T]$ ($T \ge 0$), every
order isomorphism is automatically a homeomorphism fixing $0$ and $T$. -/
abbrev TimeChange (T : ℝ) : Type := Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T

namespace TimeChange

variable {T : ℝ}

/-- Every time change on $[0, T]$ is continuous. -/
@[continuity, fun_prop]
lemma continuous (γ : TimeChange T) : Continuous γ := OrderIso.continuous γ

/-- Every time change on $[0, T]$ ($0 \le T$) fixes the left endpoint $0$. -/
@[simp, grind =]
lemma map_zero (γ : TimeChange T) (hT : 0 ≤ T) :
    γ ⟨0, le_rfl, hT⟩ = ⟨0, le_rfl, hT⟩ := by
  let z : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  exact le_antisymm ((γ.monotone (γ.symm z).2.1).trans_eq (γ.apply_symm_apply z)) (γ z).2.1

/-- Every time change on $[0, T]$ ($0 \le T$) fixes the right endpoint $T$. -/
@[simp, grind =]
lemma map_right (γ : TimeChange T) (hT : 0 ≤ T) :
    γ ⟨T, hT, le_rfl⟩ = ⟨T, hT, le_rfl⟩ := by
  let r : Icc (0 : ℝ) T := ⟨T, hT, le_rfl⟩
  exact le_antisymm (γ r).2.2 ((γ.apply_symm_apply r).symm.trans_le (γ.monotone (γ.symm r).2.2))

lemma bddAbove_range_abs_sub (γ : TimeChange T) :
    BddAbove (range fun t : Icc (0 : ℝ) T ↦ |(γ t : ℝ) - (t : ℝ)|) := by
  refine ⟨max 0 T, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hT : 0 ≤ T := t.2.1.trans t.2.2
  refine (abs_sub_le_iff.mpr ⟨by linarith [(γ t).2.2, t.2.1],
    by linarith [(γ t).2.1, t.2.2]⟩).trans (le_max_right 0 T)

end TimeChange

/-- Supremum time distortion $\sup_{t \in [0, T]} |\gamma(t) - t|$ for $T \ge 0$, and $0$ for
$T < 0$. -/
noncomputable def timeDistortion {T : ℝ} (γ : TimeChange T) : ℝ :=
  if 0 ≤ T then ⨆ t : Icc (0 : ℝ) T, |(γ t : ℝ) - (t : ℝ)| else 0

lemma timeDistortion_def {T : ℝ} (γ : TimeChange T) :
    timeDistortion γ = if 0 ≤ T then ⨆ t : Icc (0 : ℝ) T, |(γ t : ℝ) - (t : ℝ)| else 0 := rfl

lemma abs_sub_le_timeDistortion {T : ℝ} (γ : TimeChange T) (t : Icc (0 : ℝ) T) :
    |(γ t : ℝ) - (t : ℝ)| ≤ timeDistortion γ := by
  have hT : 0 ≤ T := t.2.1.trans t.2.2
  rw [timeDistortion_def, ite_eq_left hT]
  exact le_ciSup γ.bddAbove_range_abs_sub t

lemma timeDistortion_nonneg {T : ℝ} (γ : TimeChange T) : 0 ≤ timeDistortion γ := by
  rw [timeDistortion_def]; split_ifs with hT
  · exact (abs_nonneg _).trans (le_ciSup γ.bddAbove_range_abs_sub ⟨0, le_rfl, hT⟩)
  · exact le_rfl

lemma timeDistortion_le {T : ℝ} {γ : TimeChange T} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : Icc (0 : ℝ) T, |(γ t : ℝ) - (t : ℝ)| ≤ c) : timeDistortion γ ≤ c := by
  rw [timeDistortion_def]; split_ifs with hT
  · have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
    exact ciSup_le h
  · exact hc

lemma timeDistortion_lt_iff {T : ℝ} {γ : TimeChange T} {ε : ℝ} (hε : 0 < ε) :
    timeDistortion γ < ε ↔ ∀ t : Icc (0 : ℝ) T, |(γ t : ℝ) - (t : ℝ)| < ε := by
  refine ⟨fun h t ↦ (abs_sub_le_timeDistortion γ t).trans_lt h, fun h ↦ ?_⟩
  rw [timeDistortion_def]; split_ifs with hT
  · let z : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
    have : Nonempty (Icc (0 : ℝ) T) := ⟨z⟩
    have hcont : Continuous (fun t : Icc (0 : ℝ) T ↦ |(γ t : ℝ) - (t : ℝ)|) :=
      ((continuous_subtype_val.comp γ.continuous).sub continuous_subtype_val).abs
    obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.continuousOn
    exact (ciSup_le fun t ↦ ht₀ (mem_univ t)).trans_lt (h t₀)
  · exact hε

@[simp]
lemma timeDistortion_refl (T : ℝ) : timeDistortion (OrderIso.refl (Icc (0 : ℝ) T)) = 0 := by
  refine le_antisymm (timeDistortion_le le_rfl fun t ↦ by simp) (timeDistortion_nonneg _)

@[simp]
lemma timeDistortion_symm {T : ℝ} (γ : TimeChange T) :
    timeDistortion γ.symm = timeDistortion γ := by
  rw [timeDistortion_def, timeDistortion_def]; split_ifs with hT
  · rw [← γ.toEquiv.iSup_comp]
    congr 1; ext t
    change |(γ.symm (γ t) : ℝ) - (γ t : ℝ)| = |(γ t : ℝ) - (t : ℝ)|
    rw [γ.symm_apply_apply, abs_sub_comm]
  · rfl

section Uniformity

variable {T : ℝ} {E F : Type*} [UniformSpace E] [UniformSpace F]

/-- Basic entourage of the Skorokhod $J_1$ uniformity on $D([0, T], E)$ associated to a time
tolerance $\varepsilon \in \mathbb{R}$ and a state-space entourage $U \subseteq E \times E$. -/
def skorokhodEntourage (T : ℝ) (ε : ℝ) (U : Set (E × E)) :
    Set (SkorokhodIcc T E × SkorokhodIcc T E) :=
  {p | ∃ γ : TimeChange T,
    (∀ t : Icc (0 : ℝ) T, |(γ t : ℝ) - (t : ℝ)| < ε) ∧
    (∀ t : Icc (0 : ℝ) T, (p.1 (γ t), p.2 t) ∈ U)}

lemma skorokhodEntourage_def (T : ℝ) (ε : ℝ) (U : Set (E × E)) :
    skorokhodEntourage T ε U =
      {p | ∃ γ : TimeChange T,
        (∀ t : Icc (0 : ℝ) T, |(γ t : ℝ) - (t : ℝ)| < ε) ∧
        (∀ t : Icc (0 : ℝ) T, (p.1 (γ t), p.2 t) ∈ U)} := rfl

@[simp, grind =]
lemma mem_skorokhodEntourage_iff {ε : ℝ} {U : Set (E × E)}
    {p : SkorokhodIcc T E × SkorokhodIcc T E} :
    p ∈ skorokhodEntourage T ε U ↔
      ∃ γ : TimeChange T,
        (∀ t : Icc (0 : ℝ) T, |(γ t : ℝ) - (t : ℝ)| < ε) ∧
        (∀ t : Icc (0 : ℝ) T, (p.1 (γ t), p.2 t) ∈ U) := Iff.rfl

lemma skorokhodEntourage_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {U₁ U₂ : Set (E × E)} (hU : U₁ ⊆ U₂) :
    skorokhodEntourage T ε₁ U₁ ⊆ skorokhodEntourage T ε₂ U₂ := by
  rintro ⟨x, y⟩ ⟨γ, hγt, hγu⟩
  exact ⟨γ, fun t ↦ (hγt t).trans_le hε, fun t ↦ hU (hγu t)⟩

/-- Filter basis for the Skorokhod $J_1$ uniformity on `SkorokhodIcc T E`. -/
lemma hasBasis_skorokhodUniformity :
    (⨅ (q : ℝ × Set (E × E)) (_ : 0 < q.1 ∧ q.2 ∈ 𝓤 E),
      𝓟 (skorokhodEntourage T q.1 q.2)).HasBasis
      (fun q : ℝ × Set (E × E) ↦ 0 < q.1 ∧ q.2 ∈ 𝓤 E)
      (fun q ↦ skorokhodEntourage T q.1 q.2) :=
  Filter.hasBasis_biInf_principal'
    (fun q₁ hq₁ q₂ hq₂ ↦ ⟨(min q₁.1 q₂.1, q₁.2 ∩ q₂.2),
      ⟨lt_min hq₁.1 hq₂.1, Filter.inter_mem hq₁.2 hq₂.2⟩,
      skorokhodEntourage_mono (min_le_left _ _) inter_subset_left,
      skorokhodEntourage_mono (min_le_right _ _) inter_subset_right⟩)
    ⟨(1, univ), zero_lt_one, Filter.univ_mem⟩

/-- The Skorokhod $J_1$ uniform structure (and induced topology) on `SkorokhodIcc T E` for any
uniform state space `E`. -/
noncomputable instance instUniformSpace : UniformSpace (SkorokhodIcc T E) :=
  UniformSpace.ofCore
    { uniformity := ⨅ (q : ℝ × Set (E × E)) (_ : 0 < q.1 ∧ q.2 ∈ 𝓤 E),
        𝓟 (skorokhodEntourage T q.1 q.2)
      refl := hasBasis_skorokhodUniformity.ge_iff.mpr fun q hq ↦
        SetRel.id_subset_iff.mpr ⟨fun _ ↦
          ⟨OrderIso.refl _, fun t ↦ by simpa using hq.1, fun t ↦ refl_mem_uniformity hq.2⟩⟩
      symm := (hasBasis_skorokhodUniformity.tendsto_iff hasBasis_skorokhodUniformity).mpr
        fun q hq ↦ by
          rcases symm_of_uniformity hq.2 with ⟨V, hV, hVsymm, hVU⟩
          refine ⟨(q.1, V), ⟨hq.1, hV⟩, ?_⟩
          rintro ⟨x, y⟩ ⟨γ, hγt, hγv⟩
          refine ⟨γ.symm, fun t ↦ ?_, fun t ↦ ?_⟩
          · have hs := hγt (γ.symm t)
            rwa [γ.apply_symm_apply, abs_sub_comm] at hs
          · have hv := hγv (γ.symm t)
            rw [γ.apply_symm_apply] at hv
            exact hVU (hVsymm.symm _ _ hv)
      comp := ((hasBasis_skorokhodUniformity.lift'
          (monotone_id.relComp monotone_id)).le_basis_iff hasBasis_skorokhodUniformity).mpr
        fun q hq ↦ by
          rcases comp_mem_uniformity_sets hq.2 with ⟨V, hV, hVV⟩
          refine ⟨(q.1 / 2, V), ⟨half_pos hq.1, hV⟩, ?_⟩
          rintro ⟨x, z⟩ ⟨y, ⟨γ₁, hγ₁t, hγ₁v⟩, ⟨γ₂, hγ₂t, hγ₂v⟩⟩
          refine ⟨γ₂.trans γ₁, fun t ↦ ?_, fun t ↦ ?_⟩
          · calc |(γ₁ (γ₂ t) : ℝ) - (t : ℝ)|
                ≤ |(γ₁ (γ₂ t) : ℝ) - (γ₂ t : ℝ)| + |(γ₂ t : ℝ) - (t : ℝ)| := abs_sub_le _ _ _
              _ < q.1 / 2 + q.1 / 2 := add_lt_add (hγ₁t (γ₂ t)) (hγ₂t t)
              _ = q.1 := add_halves q.1
          · exact hVV ⟨y (γ₂ t), hγ₁v (γ₂ t), hγ₂v t⟩ }

/-- Basis of entourages `skorokhodEntourage T ε U` ($\varepsilon > 0$, $U \in \mathcal{U}(E)$) for
the Skorokhod $J_1$ uniformity on `SkorokhodIcc T E`. -/
lemma uniformity_hasBasis :
    (𝓤 (SkorokhodIcc T E)).HasBasis
      (fun q : ℝ × Set (E × E) ↦ 0 < q.1 ∧ q.2 ∈ 𝓤 E)
      (fun q ↦ skorokhodEntourage T q.1 q.2) :=
  hasBasis_skorokhodUniformity

/-- Neighborhood filter basis at `x : SkorokhodIcc T E` in the Skorokhod $J_1$ topology. -/
lemma nhds_hasBasis (x : SkorokhodIcc T E) :
    (𝓝 x).HasBasis (fun q : ℝ × Set (E × E) ↦ 0 < q.1 ∧ q.2 ∈ 𝓤 E)
      (fun q ↦ {y : SkorokhodIcc T E | (x, y) ∈ skorokhodEntourage T q.1 q.2}) := by
  rw [nhds_eq_comap_uniformity]
  exact uniformity_hasBasis.comap (Prod.mk x)

/-- The Borel $\sigma$-algebra on `SkorokhodIcc T E` generated by the Skorokhod $J_1$ topology. -/
noncomputable instance instMeasurableSpace : MeasurableSpace (SkorokhodIcc T E) :=
  borel (SkorokhodIcc T E)

/-- `SkorokhodIcc T E` is a Borel space with respect to its Skorokhod $J_1$ topology. -/
instance instBorelSpace : BorelSpace (SkorokhodIcc T E) := ⟨rfl⟩

/-- Post-composition by a uniformly continuous map $g : E \to F$ induces a uniformly continuous
pushforward `SkorokhodIcc.map g hg.continuous : SkorokhodIcc T E → SkorokhodIcc T F`. -/
theorem uniformContinuous_map {g : E → F} (hg : UniformContinuous g) :
    UniformContinuous (map g hg.continuous : SkorokhodIcc T E → SkorokhodIcc T F) := by
  refine (uniformity_hasBasis.tendsto_iff uniformity_hasBasis).mpr fun q hq ↦ ?_
  refine ⟨(q.1, (Prod.map g g) ⁻¹' q.2), ⟨hq.1, hg hq.2⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨γ, hγt, hγu⟩
  exact ⟨γ, hγt, fun t ↦ hγu t⟩

/-- Continuity of `SkorokhodIcc.map g` for any uniformly continuous map $g : E \to F$. -/
theorem continuous_map_of_uniformContinuous {g : E → F} (hg : UniformContinuous g) :
    Continuous (map g hg.continuous : SkorokhodIcc T E → SkorokhodIcc T F) :=
  (uniformContinuous_map hg).continuous

/-- Borel measurability of `SkorokhodIcc.map g` for any uniformly continuous map $g : E \to F$. -/
theorem measurable_map_of_uniformContinuous {g : E → F} (hg : UniformContinuous g) :
    Measurable (map g hg.continuous : SkorokhodIcc T E → SkorokhodIcc T F) :=
  (continuous_map_of_uniformContinuous hg).measurable

private instance instCompactSpaceIcc (T : ℝ) : CompactSpace (Icc (0 : ℝ) T) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-- The canonical inclusion `ofContinuous : C(Icc 0 T, E) → SkorokhodIcc T E` is uniformly
continuous (uniform convergence on compact $[0, T]$ implies $J_1$ closeness via the identity time
change). -/
theorem uniformContinuous_ofContinuous :
    UniformContinuous (ofContinuous : C(Icc (0 : ℝ) T, E) → SkorokhodIcc T E) := by
  refine (ContinuousMap.hasBasis_compactConvergenceUniformity_of_compact.tendsto_iff
    uniformity_hasBasis).mpr fun q hq ↦ ?_
  refine ⟨q.2, hq.2, fun ⟨f, g⟩ hfg ↦ ⟨OrderIso.refl _, fun t ↦ by simpa using hq.1, fun t ↦ hfg t⟩⟩

/-- The canonical inclusion `ofContinuous : C(Icc 0 T, E) → SkorokhodIcc T E` is continuous. -/
@[continuity, fun_prop]
theorem continuous_ofContinuous :
    Continuous (ofContinuous : C(Icc (0 : ℝ) T, E) → SkorokhodIcc T E) :=
  uniformContinuous_ofContinuous.continuous

end Uniformity

/-! ### Part 3: Strong-Dual Evaluation Pushforward -/

section EvalDual

variable {T : ℝ} {N : Type*} [AddCommGroup N] [Module ℝ N] [TopologicalSpace N] [ContinuousSMul ℝ N]

/-- Pointwise evaluation at $x \in N$ as a continuous linear map `StrongDual ℝ N →L[ℝ] ℝ` on the
strong dual of any real topological module with continuous scalar multiplication. -/
noncomputable def strongDualEvalCLM (x : N) : StrongDual ℝ N →L[ℝ] ℝ :=
  ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) x

@[simp, grind =]
lemma strongDualEvalCLM_apply (x : N) (φ : StrongDual ℝ N) :
    strongDualEvalCLM x φ = φ x := rfl

lemma uniformContinuous_strongDualEvalCLM (x : N) :
    UniformContinuous (strongDualEvalCLM x) :=
  uniformContinuous_of_continuousAt_zero (strongDualEvalCLM x)
    (strongDualEvalCLM x).continuous.continuousAt

/-- Strong-dual evaluation pushforward sending a càdlàg path $X \in D([0, T], N')$ in the strong
dual `StrongDual ℝ N` to the real-valued càdlàg path $t \mapsto X_t(x)$ in $D([0, T], \mathbb{R})$.
-/
noncomputable def evalDual (x : N) : SkorokhodIcc T (StrongDual ℝ N) →ₗ[ℝ] SkorokhodIcc T ℝ where
  toFun X := X.map (strongDualEvalCLM x) (strongDualEvalCLM x).continuous
  map_add' X Y := by ext t; simp
  map_smul' c X := by ext t; simp

@[simp, grind =]
lemma evalDual_apply (x : N) (X : SkorokhodIcc T (StrongDual ℝ N)) (t : Icc (0 : ℝ) T) :
    evalDual x X t = X t x := rfl

/-- For every $x \in N$, the dual evaluation map
`evalDual x : SkorokhodIcc T (StrongDual ℝ N) → SkorokhodIcc T ℝ` is uniformly continuous. -/
theorem uniformContinuous_evalDual (x : N) :
    UniformContinuous (evalDual (T := T) x) :=
  uniformContinuous_map (uniformContinuous_strongDualEvalCLM x)

/-- Continuity of `evalDual x : SkorokhodIcc T (StrongDual ℝ N) → SkorokhodIcc T ℝ`. -/
@[continuity, fun_prop]
theorem continuous_evalDual (x : N) :
    Continuous (evalDual (T := T) x) :=
  (uniformContinuous_evalDual x).continuous

/-- Borel measurability of `evalDual x : SkorokhodIcc T (StrongDual ℝ N) → SkorokhodIcc T ℝ`. -/
@[fun_prop]
theorem measurable_evalDual (x : N) :
    Measurable (evalDual (T := T) x) :=
  (continuous_evalDual x).measurable

end EvalDual

end SkorokhodIcc

/-! ### Part 4: Rescaling Equivalence with $\mathcal{D}[0, 1]$ and Borel/Cylindrical Theory -/

section RescaleEquiv

/-- Order isomorphism `[0, 1] ≃o [0, T]` ($T > 0$) given by linear scaling $u \mapsto u T$. -/
noncomputable def iccZeroOneOrderIso (T : ℝ) (hT : 0 < T) : I ≃o Icc (0 : ℝ) T where
  toFun u := ⟨(u : ℝ) * T, mul_nonneg u.2.1 hT.le,
    (mul_le_mul_of_nonneg_right u.2.2 hT.le).trans_eq (one_mul T)⟩
  invFun t := ⟨(t : ℝ) / T, div_nonneg t.2.1 hT.le, (div_le_one hT).mpr t.2.2⟩
  left_inv u := Subtype.ext (mul_div_cancel_right₀ (u : ℝ) hT.ne')
  right_inv t := Subtype.ext (div_mul_cancel₀ (t : ℝ) hT.ne')
  map_rel_iff' {u v} := by
    change (u : ℝ) * T ≤ (v : ℝ) * T ↔ (u : ℝ) ≤ (v : ℝ)
    exact mul_le_mul_iff_left₀ hT

@[simp, grind =]
lemma coe_iccZeroOneOrderIso {T : ℝ} (hT : 0 < T) (u : I) :
    ((iccZeroOneOrderIso T hT u : Icc (0 : ℝ) T) : ℝ) = (u : ℝ) * T := rfl

@[simp, grind =]
lemma coe_iccZeroOneOrderIso_symm {T : ℝ} (hT : 0 < T) (t : Icc (0 : ℝ) T) :
    ((iccZeroOneOrderIso T hT |>.symm t : I) : ℝ) = (t : ℝ) / T := rfl

private noncomputable def timeChangeTo01 {T : ℝ} (hT : 0 < T) (γ : SkorokhodIcc.TimeChange T) :
    TimeChange01 :=
  let e : I ≃o I := (iccZeroOneOrderIso T hT).trans (γ.trans (iccZeroOneOrderIso T hT).symm)
  ⟨e.toHomeomorph, e.strictMono⟩

private noncomputable def timeChangeOf01 {T : ℝ} (hT : 0 < T) (lam : TimeChange01) :
    SkorokhodIcc.TimeChange T :=
  let e01 : I ≃o I :=
    { toEquiv := lam.toHomeomorph.toEquiv
      map_rel_iff' := lam.strictMono.le_iff_le }
  (iccZeroOneOrderIso T hT).symm.trans (e01.trans (iccZeroOneOrderIso T hT))

private lemma coe_timeChangeTo01 {T : ℝ} (hT : 0 < T) (γ : SkorokhodIcc.TimeChange T) (u : I) :
    (timeChangeTo01 hT γ u : ℝ) = (γ (iccZeroOneOrderIso T hT u) : ℝ) / T := rfl

private lemma coe_timeChangeOf01 {T : ℝ} (hT : 0 < T) (lam : TimeChange01) (t : Icc (0 : ℝ) T) :
    (timeChangeOf01 hT lam t : ℝ) = (lam ((iccZeroOneOrderIso T hT).symm t) : ℝ) * T := rfl

/-- Pre-composing a càdlàg function between linear-order topological spaces with an order
isomorphism preserves the càdlàg property. -/
lemma isCadlag_comp_orderIso {α β E : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [TopologicalSpace E] {f : β → E} (hf : IsCadlag f) (φ : α ≃o β) :
    IsCadlag (f ∘ φ) where
  isRightContinuous a :=
    (hf.isRightContinuous (φ a)).comp
      (OrderIso.continuous φ).continuousAt.continuousWithinAt fun _ hs ↦ φ.strictMono hs
  tendsto_nhdsLT a := by
    obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (φ a)
    exact ⟨l, hl.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (OrderIso.continuous φ).continuousAt.continuousWithinAt
      (eventually_nhdsWithin_of_forall fun _ hs ↦ φ.strictMono hs))⟩

/-- Forward map of the rescaling isomorphism
$D([0, T], \mathbb{R}) \to \mathcal{D}[0, 1]$ ($T > 0$), sending $x$ to $u \mapsto x(u T)$. -/
noncomputable def skorokhodIccToD01 {T : ℝ} (hT : 0 < T) (x : SkorokhodIcc T ℝ) : SkorokhodD01 :=
  ⟨x ∘ iccZeroOneOrderIso T hT,
    (isCadlagOnIcc_iff_isCadlag _).mpr
      (isCadlag_comp_orderIso x.isCadlag (iccZeroOneOrderIso T hT))⟩

/-- Inverse map of the rescaling isomorphism
$\mathcal{D}[0, 1] \to D([0, T], \mathbb{R})$ ($T > 0$), sending $f$ to $t \mapsto f(t / T)$. -/
noncomputable def skorokhodD01ToIcc {T : ℝ} (hT : 0 < T) (f : SkorokhodD01) :
    SkorokhodIcc T ℝ :=
  ⟨f ∘ (iccZeroOneOrderIso T hT).symm,
    isCadlag_comp_orderIso f.toIsCadlag (iccZeroOneOrderIso T hT).symm⟩

@[simp, grind =]
lemma skorokhodIccToD01_apply {T : ℝ} (hT : 0 < T) (x : SkorokhodIcc T ℝ) (u : I) :
    skorokhodIccToD01 hT x u = x (iccZeroOneOrderIso T hT u) := rfl

@[simp, grind =]
lemma skorokhodD01ToIcc_apply {T : ℝ} (hT : 0 < T) (f : SkorokhodD01) (t : Icc (0 : ℝ) T) :
    skorokhodD01ToIcc hT f t = f ((iccZeroOneOrderIso T hT).symm t) := rfl

/-- Uniform equivalence $D([0, T], \mathbb{R}) \simeq_u \mathcal{D}[0, 1]$ ($T > 0$) given by
linear time rescaling $u \mapsto u T$. -/
noncomputable def skorokhodIccUniformEquivD01 {T : ℝ} (hT : 0 < T) :
    SkorokhodIcc T ℝ ≃ᵤ SkorokhodD01 where
  toFun := skorokhodIccToD01 hT
  invFun := skorokhodD01ToIcc hT
  left_inv x := by ext t; simp
  right_inv f := by ext u; simp
  uniformContinuous_toFun := by
    refine (SkorokhodIcc.uniformity_hasBasis.tendsto_iff Metric.uniformity_basis_dist).mpr
      fun ε hε ↦ ?_
    refine ⟨(min (ε * T / 2) (ε / 2), {p : ℝ × ℝ | dist p.1 p.2 < ε / 2}),
      ⟨lt_min (by positivity) (half_pos hε), Metric.dist_mem_uniformity (half_pos hε)⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨γ, hγt, hγu⟩
    change dist (skorokhodIccToD01 hT x) (skorokhodIccToD01 hT y) < ε
    rw [SkorokhodD01.dist_eq]
    refine (skorokhodJ1Dist_le_cost _ _ (timeChangeTo01 hT γ)).trans_lt
      ((skorokhodJ1Cost_le (c := ε / 2) (fun u ↦ ?_) (fun u ↦ ?_)).trans_lt (half_lt_self hε))
    · have ht := (hγt (iccZeroOneOrderIso T hT u)).trans_le (min_le_left _ _)
      rw [coe_timeChangeTo01]
      have hsub : (γ (iccZeroOneOrderIso T hT u) : ℝ) / T - (u : ℝ) =
          ((γ (iccZeroOneOrderIso T hT u) : ℝ) - (u : ℝ) * T) / T := by
        field_simp [hT.ne']
      rw [hsub, abs_div, abs_of_pos hT, div_le_iff₀ hT]
      exact ht.le.trans_eq (by ring)
    · have hu := hγu (iccZeroOneOrderIso T hT u)
      simp only [mem_ofPred_eq] at hu
      have heq : iccZeroOneOrderIso T hT (timeChangeTo01 hT γ u) =
          γ (iccZeroOneOrderIso T hT u) := (iccZeroOneOrderIso T hT).apply_symm_apply _
      simpa [skorokhodIccToD01_apply, heq, Real.dist_eq] using hu.le
  uniformContinuous_invFun := by
    refine (Metric.uniformity_basis_dist.tendsto_iff SkorokhodIcc.uniformity_hasBasis).mpr
      fun q ⟨hq1, hq2⟩ ↦ ?_
    rcases Metric.mem_uniformity_dist.mp hq2 with ⟨δ, hδ, hδq⟩
    let η : ℝ := min (q.1 / T) δ
    have hη : 0 < η := lt_min (div_pos hq1 hT) hδ
    refine ⟨η, hη, ?_⟩
    rintro ⟨f, g⟩ hfg
    change dist f g < η at hfg
    rw [SkorokhodD01.dist_eq] at hfg
    rcases exists_timeChange01_skorokhodJ1Cost_lt hfg with ⟨lam, hlam⟩
    refine ⟨timeChangeOf01 hT lam, fun t ↦ ?_, fun t ↦ ?_⟩
    · have hlt : |(lam ((iccZeroOneOrderIso T hT).symm t) : ℝ) - (t : ℝ) / T| < q.1 / T :=
        ((abs_timeChange_sub_le_skorokhodJ1Cost f g lam
          ((iccZeroOneOrderIso T hT).symm t)).trans_lt hlam).trans_le (min_le_left _ _)
      rw [coe_timeChangeOf01]
      have h1 : (lam ((iccZeroOneOrderIso T hT).symm t) : ℝ) * T - (t : ℝ) =
          ((lam ((iccZeroOneOrderIso T hT).symm t) : ℝ) - (t : ℝ) / T) * T := by
        field_simp [hT.ne']
      rw [h1, abs_mul, abs_of_pos hT]
      exact (mul_lt_mul_of_pos_right hlt hT).trans_eq (div_mul_cancel₀ q.1 hT.ne')
    · apply hδq
      have heq : (iccZeroOneOrderIso T hT).symm (timeChangeOf01 hT lam t) =
          lam ((iccZeroOneOrderIso T hT).symm t) := (iccZeroOneOrderIso T hT).symm_apply_apply _
      simpa [skorokhodD01ToIcc_apply, heq, Real.dist_eq] using
        ((abs_apply_sub_le_skorokhodJ1Cost f g lam
          ((iccZeroOneOrderIso T hT).symm t)).trans_lt hlam).trans_le (min_le_right _ _)

/-- Linear time-rescaling homeomorphism $D([0, T], \mathbb{R}) \simeq_t \mathcal{D}[0, 1]$ for
$T > 0$. -/
noncomputable def skorokhodIccEquivD01 {T : ℝ} (hT : 0 < T) :
    SkorokhodIcc T ℝ ≃ₜ SkorokhodD01 :=
  (skorokhodIccUniformEquivD01 hT).toHomeomorph

@[simp, grind =]
lemma skorokhodIccEquivD01_apply {T : ℝ} (hT : 0 < T) (x : SkorokhodIcc T ℝ) (u : I) :
    skorokhodIccEquivD01 hT x u = x (iccZeroOneOrderIso T hT u) := rfl

@[simp, grind =]
lemma skorokhodIccEquivD01_symm_apply {T : ℝ} (hT : 0 < T) (f : SkorokhodD01)
    (t : Icc (0 : ℝ) T) :
    (skorokhodIccEquivD01 hT).symm f t = f ((iccZeroOneOrderIso T hT).symm t) := rfl

namespace SkorokhodIcc

/-- For $T > 0$, `SkorokhodIcc T ℝ` is second-countable. -/
theorem secondCountableTopology {T : ℝ} (hT : 0 < T) :
    SecondCountableTopology (SkorokhodIcc T ℝ) :=
  (skorokhodIccEquivD01 hT).isEmbedding.secondCountableTopology

instance instSecondCountableTopology {T : ℝ} [Fact (0 < T)] :
    SecondCountableTopology (SkorokhodIcc T ℝ) :=
  secondCountableTopology Fact.out

/-- For $T > 0$, `SkorokhodIcc T ℝ` is metrizable. -/
theorem metrizableSpace {T : ℝ} (hT : 0 < T) :
    MetrizableSpace (SkorokhodIcc T ℝ) :=
  let _ : MetricSpace (SkorokhodIcc T ℝ) :=
    (skorokhodIccEquivD01 hT).isEmbedding.comapMetricSpace (skorokhodIccEquivD01 hT)
  inferInstance

instance instMetrizableSpace {T : ℝ} [Fact (0 < T)] :
    MetrizableSpace (SkorokhodIcc T ℝ) :=
  metrizableSpace Fact.out

/-- Every coordinate evaluation $x \mapsto x(t)$ ($t \in [0, T]$) on `SkorokhodIcc T ℝ` is Borel
measurable (valid for all $T \in \mathbb{R}$; for $T = 0$ evaluation at $0$ is $J_1$-continuous,
and for $T < 0$ the domain is empty). -/
@[fun_prop]
theorem measurable_eval {T : ℝ} (t : Icc (0 : ℝ) T) :
    Measurable (fun x : SkorokhodIcc T ℝ ↦ x t) := by
  have hT : 0 ≤ T := t.2.1.trans t.2.2
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · refine Continuous.measurable ?_
    rw [continuous_iff_continuousAt]; intro x
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [(nhds_hasBasis x).mem_of_mem (i := (1, {p : ℝ × ℝ | dist p.1 p.2 < ε}))
      ⟨zero_lt_one, Metric.dist_mem_uniformity hε⟩]
      with y ⟨γ, _, hγu⟩
    have ht0 : t = ⟨0, le_rfl, le_rfl⟩ := Subtype.ext (le_antisymm t.2.2 t.2.1)
    have hγ0 : γ t = t := ht0 ▸ γ.map_zero le_rfl
    simpa [hγ0, dist_comm] using hγu t
  · have heq : (fun x : SkorokhodIcc T ℝ ↦ x t) =
        (fun f : SkorokhodD01 ↦ f ((iccZeroOneOrderIso T hT_pos).symm t)) ∘
          skorokhodIccEquivD01 hT_pos := by
      ext x; simp
    rw [heq]
    exact (SkorokhodD01.measurable_eval _).comp (skorokhodIccEquivD01 hT_pos).continuous.measurable

/-- The cylindrical $\sigma$-algebra on `SkorokhodIcc T E`, generated by all coordinate evaluation
maps $x \mapsto x(t)$ for $t \in [0, T]$. Declared as a `def` to avoid typeclass diamonds with
`SkorokhodIcc.instMeasurableSpace`. -/
@[instance_reducible]
def cylindricalMeasurableSpace (T : ℝ) (E : Type*) [TopologicalSpace E] [MeasurableSpace E] :
    MeasurableSpace (SkorokhodIcc T E) :=
  ⨆ t : Icc (0 : ℝ) T, MeasurableSpace.comap (fun x : SkorokhodIcc T E ↦ x t) inferInstance

lemma cylindricalMeasurableSpace_def (T : ℝ) (E : Type*) [TopologicalSpace E]
    [MeasurableSpace E] :
    cylindricalMeasurableSpace T E =
      ⨆ t : Icc (0 : ℝ) T, MeasurableSpace.comap (fun x : SkorokhodIcc T E ↦ x t) inferInstance :=
  rfl

/-- For $T > 0$, the Borel $\sigma$-algebra on `SkorokhodIcc T ℝ` coincides with the cylindrical
$\sigma$-algebra generated by all coordinate evaluations on $[0, T]$. -/
theorem borel_eq_cylindricalMeasurableSpace {T : ℝ} (hT : 0 < T) :
    borel (SkorokhodIcc T ℝ) = cylindricalMeasurableSpace T ℝ := by
  refine le_antisymm ?_ ?_
  · let hhomeo := (skorokhodIccEquivD01 hT).toMeasurableEquiv
    have h1 : borel (SkorokhodIcc T ℝ) =
        MeasurableSpace.comap (skorokhodIccEquivD01 hT) (borel SkorokhodD01) := by
      rw [← BorelSpace.measurable_eq (α := SkorokhodIcc T ℝ),
        ← BorelSpace.measurable_eq (α := SkorokhodD01)]
      exact hhomeo.measurableEmbedding.comap_eq.symm
    rw [h1, SkorokhodD01.borel_eq_cylindricalMeasurableSpace,
      SkorokhodD01.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
    refine iSup_le fun u ↦ ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup (fun t : Icc (0 : ℝ) T ↦
      MeasurableSpace.comap (fun x : SkorokhodIcc T ℝ ↦ x t) inferInstance)
      (iccZeroOneOrderIso T hT u)
  · exact iSup_le fun t ↦ (measurable_eval t).comap_le

theorem instMeasurableSpace_eq_cylindricalMeasurableSpace {T : ℝ} (hT : 0 < T) :
    (inferInstance : MeasurableSpace (SkorokhodIcc T ℝ)) = cylindricalMeasurableSpace T ℝ :=
  borel_eq_cylindricalMeasurableSpace hT

/-- Uniqueness of Borel probability measures on `SkorokhodIcc T ℝ` ($T > 0$) agreeing on all
finite-dimensional cylinder sets over strictly increasing time grids in $[0, T]$. -/
theorem measure_eq_of_cylindrical {T : ℝ} (hT : 0 < T) {μ ν : Measure (SkorokhodIcc T ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (n : ℕ), 1 ≤ n → ∀ (t : Fin n → Icc (0 : ℝ) T), StrictMono t →
      ∀ (B : Set (Fin n → ℝ)), MeasurableSet B →
        μ {x : SkorokhodIcc T ℝ | (fun i ↦ x (t i)) ∈ B} =
          ν {x : SkorokhodIcc T ℝ | (fun i ↦ x (t i)) ∈ B}) :
    μ = ν := by
  let e := (skorokhodIccEquivD01 hT).toMeasurableEquiv
  have hmap : μ.map e = ν.map e := by
    refine SkorokhodD01.measure_eq_of_cylindrical fun n hn u hu B hB ↦ ?_
    have hmB : MeasurableSet {f : SkorokhodD01 | (fun i ↦ f (u i)) ∈ B} :=
      (Measurable.of_eval fun i ↦ SkorokhodD01.measurable_eval (u i)) hB
    rw [Measure.map_apply e.measurable hmB, Measure.map_apply e.measurable hmB]
    exact h n hn (fun i ↦ iccZeroOneOrderIso T hT (u i))
      ((iccZeroOneOrderIso T hT).strictMono.comp hu) B hB
  calc μ = (μ.map e).map e.symm := (e.map_symm_map (μ := μ)).symm
    _ = (ν.map e).map e.symm := by rw [hmap]
    _ = ν := e.map_symm_map (μ := ν)

/-- Uniqueness of Borel probability measures on `SkorokhodIcc T ℝ` ($T > 0$) agreeing on all
finite-dimensional cylinder sets. -/
theorem measure_eq_of_fin_eval {T : ℝ} (hT : 0 < T) {μ ν : Measure (SkorokhodIcc T ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (n : ℕ) (t : Fin n → Icc (0 : ℝ) T) (B : Set (Fin n → ℝ)), MeasurableSet B →
      μ {x : SkorokhodIcc T ℝ | (fun i ↦ x (t i)) ∈ B} =
        ν {x : SkorokhodIcc T ℝ | (fun i ↦ x (t i)) ∈ B}) :
    μ = ν :=
  measure_eq_of_cylindrical hT fun n _ t _ B hB ↦ h n t B hB

/-- Uniqueness of Borel probability measures on `SkorokhodIcc T ℝ` ($T > 0$) with identical
finite-dimensional pushforward distributions. -/
theorem measure_eq_of_map_eval {T : ℝ} (hT : 0 < T) {μ ν : Measure (SkorokhodIcc T ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (n : ℕ) (t : Fin n → Icc (0 : ℝ) T),
      μ.map (fun x : SkorokhodIcc T ℝ ↦ fun i ↦ x (t i)) =
        ν.map (fun x : SkorokhodIcc T ℝ ↦ fun i ↦ x (t i))) :
    μ = ν := by
  refine measure_eq_of_fin_eval hT fun n t B hB ↦ ?_
  have hm : Measurable (fun x : SkorokhodIcc T ℝ ↦ fun i ↦ x (t i)) :=
    Measurable.of_eval fun i ↦ measurable_eval (t i)
  change μ ((fun x i ↦ x (t i)) ⁻¹' B) = ν ((fun x i ↦ x (t i)) ⁻¹' B)
  rw [← Measure.map_apply hm hB, ← Measure.map_apply hm hB, h n t]

end SkorokhodIcc

end RescaleEquiv

end ProbabilityTheory
