module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.Pathwise
public import TauCeti.Probability.BrownianMotion.QuadraticVariation

import PaperLib.Probability.FunctionalLimit.Donsker
import TauCeti.Probability.Moments.Chebyshev

/-!
# Probabilistic Brownian Itô Formulas and Pathwise Quadratic-Variation Witnesses

Probabilistic consequences of Föllmer's pathwise Itô calculus for real Brownian and pre-Brownian
motion on `[0, T]`, together with deterministic `[0, 1]` separation witnesses:

1. **Brownian covariation bridge (`covariationSum_self_eq_quadraticSum`)**: identification of the
   diagonal deterministic `covariationSum` with `TauCeti.Probability.quadraticSum`.
2. **Almost-sure, in-probability, and mean-square Brownian Itô formulas**:
   - `IsBrownianReal.exists_strictMono_ae_hasPathwiseQuadVarAlong`: almost-sure subsequence
     pathwise quadratic variation with linear clock `StieltjesFunction.id` on `[0, T]` along any
     vanishing-mesh deterministic partition sequence.
   - `IsBrownianReal.tendstoInMeasure_leftItoSum_comp`: convergence in `P`-probability of Brownian
     left Riemann–Itô sums for `C²` functions along full vanishing-mesh partition sequences.
   - `IsPreBrownianReal.tendsto_integral_sq_leftItoSum_self_sub`: exact `L²(P)` convergence of
     quadratic self-sums for pre-Brownian motion.
3. **Domain-authentic `[0, 1]` witnesses**: existence of a continuous deterministic trajectory with
   unit quadratic variation (`exists_hasPathwiseQuadVarAlong_id_uniformGrid_one`), zero quadratic
   variation of `id` (`hasPathwiseQuadVarAlong_id_const_zero`), and separation from
   `StieltjesFunction.id` (`not_hasPathwiseQuadVarAlong_id_id`).

## Main declarations

* `ProbabilityTheory.covariationSum_self_eq_quadraticSum`.
* `ProbabilityTheory.IsBrownianReal.exists_strictMono_ae_hasPathwiseQuadVarAlong`,
  `ProbabilityTheory.IsBrownianReal.tendstoInMeasure_leftItoSum_comp`,
  `ProbabilityTheory.IsPreBrownianReal.tendsto_integral_sq_leftItoSum_self_sub`.
* `ProbabilityTheory.exists_hasPathwiseQuadVarAlong_id_uniformGrid_one`,
  `ProbabilityTheory.hasPathwiseQuadVarAlong_id_const_zero`,
  `ProbabilityTheory.not_hasPathwiseQuadVarAlong_id_id`.
-/

public section

open Filter MeasureTheory Set Finset
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Probabilistic Brownian pathwise and in-probability Itô formulas -/

section BrownianIto

/-- Bridge from diagonal `covariationSum` to `TauCeti.Probability.quadraticSum` on `ℝ≥0`. -/
theorem covariationSum_self_eq_quadraticSum {n : ℕ} {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (τ : Fin (n + 1) → ℝ≥0) (ω : Ω) :
    covariationSum (B · ω) (B · ω) τ = TauCeti.Probability.quadraticSum B τ ω := by
  rw [covariationSum_self, TauCeti.Probability.quadraticSum_def]

private lemma exists_strictMono_ae_forall_countable {Ω α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Countable α] {f : α → ℕ → Ω → ℝ} {g : α → Ω → ℝ}
    (h : ∀ q : α, TendstoInMeasure P (f q) atTop (g q)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, ∀ q : α, Tendsto (fun m ↦ f q (φ m) ω) atTop (𝓝 (g q ω)) := by
  rcases isEmpty_or_nonempty α with hEmpty | _
  · exact ⟨id, strictMono_id, .of_forall fun _ q ↦ hEmpty.elim q⟩
  · obtain ⟨e, he⟩ := exists_surjective_nat α
    have hstep (k : ℕ) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
        ∃ χ : ℕ → ℕ, StrictMono χ ∧
          ∀ᵐ ω ∂P, Tendsto (fun m ↦ f (e k) (ψ (χ m)) ω) atTop (𝓝 (g (e k) ω)) :=
      ((h (e k)).comp hψ.tendsto_atTop).exists_seq_tendsto_ae
    let Ψ : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
      Nat.rec ⟨id, strictMono_id⟩ fun k prev ↦
        ⟨prev.1 ∘ (hstep k prev.1 prev.2).choose,
          prev.2.comp (hstep k prev.1 prev.2).choose_spec.1⟩
    have hΨ_succ (k m : ℕ) :
        (Ψ (k + 1)).1 m = (Ψ k).1 ((hstep k (Ψ k).1 (Ψ k).2).choose m) := rfl
    let φ : ℕ → ℕ := fun m ↦ (Ψ m).1 m
    have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦ by
      have hχ := (hstep m (Ψ m).1 (Ψ m).2).choose_spec.1
      rw [show φ (m + 1) = (Ψ (m + 1)).1 (m + 1) from rfl, hΨ_succ]
      exact (Ψ m).2 ((Nat.lt_succ_self m).trans_le (hχ.id_le (m + 1)))
    have hfactor : ∀ ⦃j m : ℕ⦄, j ≤ m → ∀ x : ℕ, ∃ r ≥ x, (Ψ m).1 x = (Ψ j).1 r := by
      intro j m hjm; induction hjm with
      | refl => exact fun x ↦ ⟨x, le_rfl, rfl⟩
      | @step m _ ih =>
        intro x; have hχ := (hstep m (Ψ m).1 (Ψ m).2).choose_spec.1
        obtain ⟨r, hr, heq⟩ := ih ((hstep m (Ψ m).1 (Ψ m).2).choose x)
        exact ⟨r, (hχ.id_le x).trans hr, (hΨ_succ m x).trans heq⟩
    refine ⟨φ, hφ, ?_⟩
    filter_upwards [ae_all_iff.mpr fun k ↦ (hstep k (Ψ k).1 (Ψ k).2).choose_spec.2] with ω hω q
    obtain ⟨k, rfl⟩ := he q
    have hex (m : ℕ) : ∃ r : ℕ, k + 1 ≤ m → m ≤ r ∧ φ m = (Ψ (k + 1)).1 r := by
      by_cases hkm : k + 1 ≤ m
      · obtain ⟨r, hr, heq⟩ := hfactor hkm m; exact ⟨r, fun _ ↦ ⟨hr, heq⟩⟩
      · exact ⟨0, fun hc ↦ absurd hc hkm⟩
    choose τ hτ using hex
    refine ((hω k).comp (tendsto_atTop_mono' atTop
      ((eventually_ge_atTop (k + 1)).mono fun m hm ↦ (hτ m hm).1) tendsto_id)).congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with m hm
    exact congrArg (f (e k) · ω) (hτ m hm).2.symm

private lemma abs_prefix_sub_clipped_le {N : ℕ} {g : Fin (N + 1) → ℝ≥0} (hg : Monotone g)
    (X : ℝ≥0 → ℝ) (u : ℝ≥0) :
    |(∑ i : Fin N, if (g i.succ : ℝ) ≤ (u : ℝ) then (X (g i.succ) - X (g i.castSucc)) ^ 2 else 0) -
      ∑ i : Fin N, (X (min (g i.succ) u) - X (min (g i.castSucc) u)) ^ 2| ≤
      ∑ i : Fin N, if (g i.castSucc : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) < (g i.succ : ℝ) then
        (X (min (g i.succ) u) - X (min (g i.castSucc) u)) ^ 2 else 0 := by
  rw [← sum_sub_distrib]; refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  have hle : g i.castSucc ≤ g i.succ := hg (Fin.castSucc_le_succ i)
  by_cases h1 : g i.succ ≤ u
  · have h1' : (g i.succ : ℝ) ≤ (u : ℝ) := NNReal.coe_le_coe.mpr h1
    have hnot : ¬ ((g i.castSucc : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) < (g i.succ : ℝ)) :=
      fun hc ↦ not_lt_of_ge h1' hc.2
    simp only [h1', ↓reduceIte, min_eq_left h1, min_eq_left (hle.trans h1), sub_self, abs_zero,
      hnot, le_rfl]
  · have hu_lt : u < g i.succ := lt_of_not_ge h1
    have h1' : ¬ ((g i.succ : ℝ) ≤ (u : ℝ)) := by exact_mod_cast h1
    by_cases h2 : g i.castSucc ≤ u
    · simp only [h1', ↓reduceIte, zero_sub, abs_neg, NNReal.coe_le_coe.mpr h2,
        NNReal.coe_lt_coe.mpr hu_lt, and_self,
        abs_of_nonneg (sq_nonneg (X (min (g i.succ) u) - X (min (g i.castSucc) u))), le_rfl]
    · simp only [h1', show ¬ ((g i.castSucc : ℝ) ≤ (u : ℝ)) by exact_mod_cast h2, false_and,
        ↓reduceIte, min_eq_right hu_lt.le, min_eq_right (lt_of_not_ge h2).le, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, abs_zero, le_rfl]

private lemma tendsto_of_monotone_rat_dense {F : ℕ → ℝ → ℝ} {a b : ℝ}
    (hF_mono : ∀ m, MonotoneOn (F m) (Icc a b))
    (hF_a : Tendsto (fun m ↦ F m a) atTop (𝓝 0))
    (hF_b : Tendsto (fun m ↦ F m b) atTop (𝓝 (b - a)))
    (hF_rat : ∀ q : ℚ, (q : ℝ) ∈ Icc a b → Tendsto (fun m ↦ F m q) atTop (𝓝 ((q : ℝ) - a)))
    {t : ℝ} (ht : t ∈ Icc a b) :
    Tendsto (fun m ↦ F m t) atTop (𝓝 (t - a)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hlow : ∀ᶠ m in atTop, (t - a) - ε < F m t := by
    rcases eq_or_lt_of_le ht.1 with has_eq | hlt
    · rw [has_eq.symm, sub_self]; exact hF_a.eventually (Ioi_mem_nhds (by linarith))
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hlt (sub_lt_self t (half_pos hε)))
      have hq_mem : (q : ℝ) ∈ Icc a b := ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans ht.2⟩
      filter_upwards [(hF_rat q hq_mem).eventually
        (Ioi_mem_nhds (sub_lt_self ((q : ℝ) - a) (half_pos hε)))] with
        m (hm : (q : ℝ) - a - ε / 2 < F m q)
      linarith [(le_max_right a (t - ε / 2)).trans_lt hq1, hF_mono m hq_mem ht hq2.le]
  have hhigh : ∀ᶠ m in atTop, F m t < (t - a) + ε := by
    rcases eq_or_lt_of_le ht.2 with htb_eq | hlt
    · rw [htb_eq]; exact hF_b.eventually (Iio_mem_nhds (by linarith))
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_min hlt (lt_add_of_pos_right t (half_pos hε)))
      have hr_mem : (r : ℝ) ∈ Icc a b := ⟨ht.1.trans hr1.le, hr2.le.trans (min_le_left _ _)⟩
      filter_upwards [(hF_rat r hr_mem).eventually
        (Iio_mem_nhds (lt_add_of_pos_right ((r : ℝ) - a) (half_pos hε)))] with
        m (hm : F m r < (r : ℝ) - a + ε / 2)
      linarith [hr2.trans_le (min_le_right b (t + ε / 2)), hF_mono m ht hr_mem hr1.le]
  filter_upwards [hlow, hhigh] with m hlo hhi
  exact Real.dist_eq _ _ ▸ abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma clipped_grid_mesh {N : ℕ} {g : Fin (N + 1) → ℝ≥0} (hg : Monotone g)
    {δ : ℝ} (hmesh : ∀ i : Fin N, (g i.succ : ℝ) - g i.castSucc ≤ δ) (u : ℝ≥0) (i : Fin N) :
    ((min (g i.succ) u : ℝ≥0) : ℝ) - (min (g i.castSucc) u : ℝ≥0) ≤ δ := by
  have hle : g i.castSucc ≤ g i.succ := hg (Fin.castSucc_le_succ i)
  simp only [NNReal.coe_min]
  refine (?_ : min (g i.succ : ℝ) u - min (g i.castSucc : ℝ) u ≤
      (g i.succ : ℝ) - g i.castSucc).trans (hmesh i)
  rcases le_total (g i.succ : ℝ) u with h1 | h1
  · rw [min_eq_left h1, min_eq_left ((NNReal.coe_le_coe.mpr hle).trans h1)]
  · rcases le_total (g i.castSucc : ℝ) u with h2 | h2
    · rw [min_eq_right h1, min_eq_left h2]; linarith
    · rw [min_eq_right h1, min_eq_right h2]; linarith [NNReal.coe_le_coe.mpr hle]

private lemma hasPathwiseQuadVarAlong_of_ae_clipped_quadraticSum
    {W : ℝ≥0 → ℝ} {T : ℝ≥0} (hcont : Continuous W)
    {N : ℕ → ℕ} {grid : ∀ m : ℕ, Fin (N m + 1) → ℝ≥0}
    (hgrid_mono : ∀ m, Monotone (grid m)) (hgrid_zero : ∀ m, grid m 0 = 0)
    (hgrid_last : ∀ m, grid m (Fin.last (N m)) = T)
    {δ : ℕ → ℝ} (hmesh : ∀ m (i : Fin (N m)), (grid m i.succ : ℝ) - grid m i.castSucc ≤ δ m)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hclip_T : Tendsto (fun m ↦ ∑ i : Fin (N m),
        (W (min (grid m i.succ) T) - W (min (grid m i.castSucc) T)) ^ 2) atTop (𝓝 (T : ℝ)))
    (hclip_rat : ∀ (q : ℚ) (hq : (q : ℝ) ∈ Icc 0 (T : ℝ)),
      Tendsto (fun m ↦ ∑ i : Fin (N m),
        (W (min (grid m i.succ) ⟨q, hq.1⟩) - W (min (grid m i.castSucc) ⟨q, hq.1⟩)) ^ 2)
        atTop (𝓝 (q : ℝ))) :
    HasPathwiseQuadVarAlong (fun t ↦ W t.toNNReal) StieltjesFunction.id 0 T atTop
      (fun m i ↦ (grid m i : ℝ)) := by
  let X : ℝ → ℝ := fun t ↦ W t.toNNReal
  have hX_cont : Continuous X := hcont.comp continuous_real_toNNReal
  have hτ_mono (m : ℕ) : Monotone (fun i ↦ (grid m i : ℝ)) :=
    fun _ _ hij ↦ NNReal.coe_le_coe.mpr (hgrid_mono m hij)
  have hprefix_u (u : ℝ≥0) (hu : u ≤ T)
      (hclip_lim : Tendsto (fun m ↦ ∑ i : Fin (N m),
        (W (min (grid m i.succ) u) - W (min (grid m i.castSucc) u)) ^ 2) atTop (𝓝 (u : ℝ))) :
      Tendsto (fun m ↦ ∑ i : Fin (N m),
        if (grid m i.succ : ℝ) ≤ (u : ℝ) then
          (X (grid m i.succ) - X (grid m i.castSucc)) ^ 2 else 0) atTop (𝓝 ((u : ℝ) - 0)) := by
    have hX_coe (s : ℝ≥0) : X (s : ℝ) = W s := by simp [X]
    simp_rw [hX_coe, sub_zero]
    obtain ⟨B, hB_nn, hB_bd, hB_lim⟩ := exists_max_sq_oscillation (a := 0) (b := (u : ℝ))
      hX_cont.continuousOn (fun m _ _ hij ↦ NNReal.coe_le_coe.mpr
        (min_le_min_right u (hgrid_mono m hij)))
      (fun m ↦ by simp [hgrid_zero m])
      (fun m ↦ by simp [hgrid_last m, min_eq_right hu])
      (fun m i ↦ clipped_grid_mesh (hgrid_mono m) (hmesh m) u i) hδ
    simp_rw [hX_coe] at hB_bd
    have herr := tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_prefix_sub_clipped_le (hgrid_mono m) W u).trans
          (sum_straddle_le (hτ_mono m) (hB_nn m) (fun i ↦ ⟨sq_nonneg _, hB_bd m i⟩) (u : ℝ))) hB_lim
    simpa using hclip_lim.add herr
  let F (m : ℕ) (t : ℝ) : ℝ := ∑ i : Fin (N m),
    if (grid m i.succ : ℝ) ≤ t then (X (grid m i.succ) - X (grid m i.castSucc)) ^ 2 else 0
  have hF_mono (m : ℕ) : MonotoneOn (F m) (Icc 0 (T : ℝ)) := fun s _ t _ hst ↦
    sum_le_sum fun _ _ ↦ by
      split_ifs with h1 h2; exacts [le_rfl, absurd (h1.trans hst) h2, sq_nonneg _, le_rfl]
  have hF_zero : Tendsto (fun m ↦ F m 0) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun m ↦ (sum_eq_zero fun i _ ↦ ?_).symm
    split_ifs with h1
    · have hs0 : grid m i.succ = 0 := le_antisymm (NNReal.coe_le_coe.mp h1) zero_le
      simp [hs0, le_antisymm ((hgrid_mono m (Fin.castSucc_le_succ i)).trans_eq hs0) zero_le]
    · rfl
  exact hasPathwiseQuadVarAlong_of_tendsto_prefix_sum T.coe_nonneg hX_cont.continuousOn
    continuous_id.continuousOn hτ_mono (fun m ↦ by simp [hgrid_zero m])
    (fun m ↦ by simp [hgrid_last m]) hmesh hδ fun t ht ↦
    tendsto_of_monotone_rat_dense hF_mono hF_zero (hprefix_u T le_rfl hclip_T)
      (fun q hq ↦ hprefix_u ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2) (hclip_rat q hq)) ht

/-- **Almost-sure subsequence Föllmer pathwise quadratic variation of Brownian motion**: for any
standard real Brownian motion `IsBrownianReal W P` and any deterministic vanishing-mesh partition
sequence `grid` of `[0, T]`, there exists `StrictMono φ` along which almost every Brownian path
satisfies `HasPathwiseQuadVarAlong` with linear clock `StieltjesFunction.id` on `[0, T]`. -/
theorem IsBrownianReal.exists_strictMono_ae_hasPathwiseQuadVarAlong
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) {T : ℝ≥0} {N : ℕ → ℕ}
    {grid : ∀ m : ℕ, Fin (N m + 1) → ℝ≥0}
    (hgrid_mono : ∀ m, Monotone (grid m)) (hgrid_zero : ∀ m, grid m 0 = 0)
    (hgrid_last : ∀ m, grid m (Fin.last (N m)) = T)
    {δ : ℕ → ℝ} (hmesh : ∀ m (i : Fin (N m)), (grid m i.succ : ℝ) - grid m i.castSucc ≤ δ m)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P,
      HasPathwiseQuadVarAlong (fun t ↦ W t.toNNReal ω) StieltjesFunction.id 0 T atTop
        (fun m i ↦ (grid (φ m) i : ℝ)) := by
  have hclip_prob (u : ℝ≥0) (hu : u ≤ T) :
      TendstoInMeasure P
        (fun m ↦ TauCeti.Probability.quadraticSum W (fun i ↦ min (grid m i) u))
        atTop (fun _ ↦ (u : ℝ)) := by
    have hc_zero (m : ℕ) : min (grid m 0) u = 0 := by rw [hgrid_zero m, zero_min]
    have hc_last (m : ℕ) : min (grid m (Fin.last (N m))) u = u := by
      rw [hgrid_last m, min_eq_right hu]
    have htm := hW.toIsPreBrownianReal.tendstoInMeasure_quadraticSum
      (fun m _ _ hij ↦ min_le_min_right u (hgrid_mono m hij)) hc_zero hc_last
      (fun m i ↦ clipped_grid_mesh (hgrid_mono m) (hmesh m) u i) hδ
    rwa [NNReal.coe_zero, sub_zero] at htm
  let uOf (idx : Unit ⊕ {q : ℚ // (q : ℝ) ∈ Icc 0 (T : ℝ)}) : ℝ≥0 :=
    idx.elim (fun _ ↦ T) fun q ↦ ⟨q.1, q.2.1⟩
  obtain ⟨φ, hφ, hae⟩ := exists_strictMono_ae_forall_countable (P := P)
    (f := fun idx m ↦ TauCeti.Probability.quadraticSum W (fun i ↦ min (grid m i) (uOf idx)))
    (g := fun idx _ ↦ (uOf idx : ℝ))
    (fun idx ↦ hclip_prob (uOf idx)
      (idx.casesOn (fun _ ↦ le_rfl) fun q ↦ NNReal.coe_le_coe.mp q.2.2))
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hW.cont, hae] with ω hcont hω
  have hω_T := hω (.inl ())
  simp only [TauCeti.Probability.quadraticSum_def, uOf] at hω_T
  have hω_q (q : ℚ) (hq : (q : ℝ) ∈ Icc 0 (T : ℝ)) := hω (.inr ⟨q, hq⟩)
  simp only [TauCeti.Probability.quadraticSum_def, uOf] at hω_q
  exact hasPathwiseQuadVarAlong_of_ae_clipped_quadraticSum hcont
    (fun m ↦ hgrid_mono (φ m)) (fun m ↦ hgrid_zero (φ m)) (fun m ↦ hgrid_last (φ m))
    (fun m i ↦ hmesh (φ m) i) (hδ.comp hφ.tendsto_atTop) hω_T hω_q

/-- **Convergence in probability of Brownian Riemann–Itô sums**: for any standard real Brownian
motion `IsBrownianReal W P`, `f : ℝ → ℝ` of class `C²`, and deterministic vanishing-mesh partition
sequence `grid` of `[0, T]`, the left Riemann–Itô sums converge in `P`-probability to
`f (W T ω) - f (W 0 ω) - (1 / 2) * ∫ s in (0 : ℝ)..T, deriv (deriv f) (W s.toNNReal ω)`. -/
theorem IsBrownianReal.tendstoInMeasure_leftItoSum_comp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {T : ℝ≥0}
    {N : ℕ → ℕ} {grid : ∀ m : ℕ, Fin (N m + 1) → ℝ≥0}
    (hgrid_mono : ∀ m, Monotone (grid m)) (hgrid_zero : ∀ m, grid m 0 = 0)
    (hgrid_last : ∀ m, grid m (Fin.last (N m)) = T)
    {δ : ℕ → ℝ} (hmesh : ∀ m (i : Fin (N m)), (grid m i.succ : ℝ) - grid m i.castSucc ≤ δ m)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun m ω ↦ ∑ i : Fin (N m),
        deriv f (W (grid m i.castSucc) ω) * (W (grid m i.succ) ω - W (grid m i.castSucc) ω))
      atTop
      (fun ω ↦ f (W T ω) - f (W 0 ω) -
        (1 / 2) * ∫ s in (0 : ℝ)..T, deriv (deriv f) (W s.toNNReal ω)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hf'_cont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hm_approx (m : ℕ) : AEStronglyMeasurable
      (fun ω ↦ ∑ i : Fin (N m),
        deriv f (W (grid m i.castSucc) ω) * (W (grid m i.succ) ω - W (grid m i.castSucc) ω)) P :=
    Finset.aestronglyMeasurable_fun_sum univ fun _ _ ↦
      (hf'_cont.comp_aestronglyMeasurable (hW.aemeasurable _).aestronglyMeasurable).mul
        ((hW.aemeasurable _).aestronglyMeasurable.sub (hW.aemeasurable _).aestronglyMeasurable)
  refine (exists_seq_tendstoInMeasure_atTop_iff hm_approx).mpr fun ns hns ↦ ?_
  obtain ⟨φ, hφ, hae⟩ := hW.exists_strictMono_ae_hasPathwiseQuadVarAlong
    (fun m ↦ hgrid_mono (ns m)) (fun m ↦ hgrid_zero (ns m)) (fun m ↦ hgrid_last (ns m))
    (fun m i ↦ hmesh (ns m) i) (hδ.comp hns.tendsto_atTop)
  refine ⟨φ, hφ, hae.mono fun ω hω ↦ ?_⟩
  simpa only [leftItoSum_def, Function.comp_apply, Real.toNNReal_coe, Real.toNNReal_zero]
    using hω.tendsto_leftItoSum_comp_id T.coe_nonneg hf

/-- **Exact `L²(P)` quadratic Itô convergence for pre-Brownian motion**: for `IsPreBrownianReal B P`
and any deterministic vanishing-mesh partition sequence `grid` of `[0, T]`, the mean-square error
`∫ ω, (leftItoSum (B · ω) (B · ω) (grid m) - (B T ω ^ 2 - B 0 ω ^ 2 - T) / 2) ^ 2 ∂P`
tends to `0`. -/
theorem IsPreBrownianReal.tendsto_integral_sq_leftItoSum_self_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) {T : ℝ≥0} {N : ℕ → ℕ}
    {grid : ∀ m : ℕ, Fin (N m + 1) → ℝ≥0}
    (hgrid_mono : ∀ m, Monotone (grid m)) (hgrid_zero : ∀ m, grid m 0 = 0)
    (hgrid_last : ∀ m, grid m (Fin.last (N m)) = T)
    {δ : ℕ → ℝ} (hmesh : ∀ m (i : Fin (N m)), (grid m i.succ : ℝ) - grid m i.castSucc ≤ δ m)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ ω,
        (leftItoSum (B · ω) (B · ω) (grid m) -
          (B T ω ^ 2 - B 0 ω ^ 2 - (T : ℝ)) / 2) ^ 2 ∂P) atTop (𝓝 0) := by
  have hq := hB.tendsto_integral_sq_quadraticSum_sub hgrid_mono hgrid_zero hgrid_last hmesh hδ
  simp only [NNReal.coe_zero, sub_zero] at hq
  have heq (m : ℕ) : (∫ ω, (leftItoSum (B · ω) (B · ω) (grid m) -
        (B T ω ^ 2 - B 0 ω ^ 2 - (T : ℝ)) / 2) ^ 2 ∂P) =
      (1 / 4 : ℝ) * ∫ ω, (TauCeti.Probability.quadraticSum B (grid m) ω - (T : ℝ)) ^ 2 ∂P := by
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [leftItoSum_self, hgrid_last m, hgrid_zero m, covariationSum_self_eq_quadraticSum]; ring
  simp_rw [heq]; simpa using hq.const_mul (1 / 4 : ℝ)

end BrownianIto

/-! ### Domain-authentic nontriviality witnesses -/

section Witnesses

private lemma ae_tendsto_of_geometric_integral_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ} (hZ : ∀ m, MemLp (Z m) 2 P)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ m, ∫ ω, (Z m ω) ^ 2 ∂P ≤ C * (1 / 2 : ℝ) ^ m) :
    ∀ᵐ ω ∂P, Tendsto (fun m ↦ Z m ω) atTop (𝓝 0) := by
  have hk_ae (k : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, |Z m ω| < 1 / ((k + 1 : ℕ) : ℝ) := by
    let ε : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
    have hε : 0 < ε := by positivity
    let s (m : ℕ) : Set Ω := {ω | ε ≤ |Z m ω|}
    have hs_le (m : ℕ) : P (s m) ≤ ENNReal.ofReal ((C / ε ^ 2) * (1 / 2 : ℝ) ^ m) := by
      have hm := TauCeti.meas_ge_le_integral_norm_sq_div_sq (hZ m).norm.integrable_sq hε
      simp only [Real.norm_eq_abs, sq_abs] at hm
      exact hm.trans (ENNReal.ofReal_le_ofReal
        ((div_le_div_of_nonneg_right (hbound m) (sq_nonneg ε)).trans_eq (by ring)))
    have hsum_real : Summable (fun m : ℕ ↦ (C / ε ^ 2) * (1 / 2 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (C / ε ^ 2)
    have hsum_ne_top : ∑' m, P (s m) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hs_le)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real]
      exact ENNReal.ofReal_ne_top
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) (measure_limsup_atTop_eq_zero (μ := P) hsum_ne_top)
    rw [Filter.mem_limsup_iff_frequently_mem]
    simpa only [Set.mem_ofPred_eq, Filter.not_eventually, not_lt, s, ε] using hω
  filter_upwards [ae_all_iff.mpr hk_ae] with ω hω
  rw [Metric.tendsto_nhds]; intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hk_lt : 1 / ((k + 1 : ℕ) : ℝ) < δ := by
    have hk1 : 1 / δ < ((k + 1 : ℕ) : ℝ) := hk.trans (by exact_mod_cast Nat.lt_succ_self k)
    rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hδ).mp hk1]
  filter_upwards [hω k] with m hm
  rw [Real.dist_eq, sub_zero]; exact hm.trans hk_lt

/-- **Positive deterministic witness with strictly positive quadratic variation**: there exists a
continuous deterministic trajectory `X : ℝ → ℝ` satisfying `HasPathwiseQuadVarAlong` on `[0, 1]`
with linear clock `StieltjesFunction.id` (total quadratic variation `1`) along `uniformGrid 1`. -/
theorem exists_hasPathwiseQuadVarAlong_id_uniformGrid_one :
    ∃ X : ℝ → ℝ, HasPathwiseQuadVarAlong X StieltjesFunction.id 0 1 atTop (uniformGrid 1) := by
  let hB := isBrownianReal_gluedWienerProcess
  let gNN (m : ℕ) (i : Fin (2 ^ m + 1)) : ℝ≥0 :=
    ⟨uniformGrid 1 m i, by rw [uniformGrid_apply]; positivity⟩
  have hg_mono (m : ℕ) : Monotone (gNN m) := fun _ _ hij ↦ monotone_uniformGrid zero_le_one m hij
  have hg_zero (m : ℕ) : gNN m 0 = 0 := NNReal.eq (uniformGrid_zero_index 1 m)
  have hg_last (m : ℕ) : gNN m (Fin.last (2 ^ m)) = 1 := NNReal.eq (uniformGrid_last 1 m)
  have hg_mesh (m : ℕ) (i : Fin (2 ^ m)) :
      (gNN m i.succ : ℝ) - gNN m i.castSucc ≤ (1 / 2 : ℝ) ^ m := by
    change uniformGrid 1 m i.succ - uniformGrid 1 m i.castSucc ≤ (1 / 2 : ℝ) ^ m
    rw [uniformGrid_succ_sub_castSucc]; exact (one_div_pow (2 : ℝ) m).symm.le
  have hδ : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hclip_ae (u : ℝ≥0) (hu : u ≤ 1) : ∀ᵐ ω ∂stdWienerInfinitePi,
      Tendsto (fun m ↦ TauCeti.Probability.quadraticSum gluedWienerProcess
        (fun i ↦ min (gNN m i) u) ω) atTop (𝓝 (u : ℝ)) := by
    let Z (m : ℕ) (ω : ℕ → C(unitInterval, ℝ)) : ℝ :=
      TauCeti.Probability.quadraticSum gluedWienerProcess (fun i ↦ min (gNN m i) u) ω - (u : ℝ)
    have hZ_lp (m : ℕ) : MemLp (Z m) 2 stdWienerInfinitePi :=
      (hB.toIsPreBrownianReal.memLp_quadraticSum _).sub (memLp_const _)
    have hZ_bd (m : ℕ) : ∫ ω, Z m ω ^ 2 ∂stdWienerInfinitePi ≤ 2 * (1 / 2 : ℝ) ^ m := by
      have hle := hB.toIsPreBrownianReal.integral_sq_quadraticSum_sub_le
        (fun _ _ hij ↦ min_le_min_right u (hg_mono m hij))
        (fun i ↦ clipped_grid_mesh (hg_mono m) (hg_mesh m) u i)
      simp only [hg_last m, min_eq_right hu, hg_zero m, zero_min, NNReal.coe_zero, sub_zero] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right
        (by linarith [show (u : ℝ) ≤ 1 from NNReal.coe_le_coe.mpr hu]) (by positivity))
    filter_upwards [ae_tendsto_of_geometric_integral_sq hZ_lp (by norm_num) hZ_bd] with ω hω
    simpa [Z] using hω.add_const (u : ℝ)
  let uOf (idx : Unit ⊕ {q : ℚ // (q : ℝ) ∈ Icc 0 (1 : ℝ)}) : ℝ≥0 :=
    idx.elim (fun _ ↦ 1) fun q ↦ ⟨q.1, q.2.1⟩
  obtain ⟨ω₀, hω₀⟩ := (ae_all_iff.mpr fun idx ↦ hclip_ae (uOf idx)
    (idx.casesOn (fun _ ↦ le_rfl) fun q ↦ NNReal.coe_le_coe.mp q.2.2)).exists
  have hω₀_T := hω₀ (.inl ())
  simp only [TauCeti.Probability.quadraticSum_def, uOf] at hω₀_T
  have hω₀_q (q : ℚ) (hq : (q : ℝ) ∈ Icc 0 (1 : ℝ)) := hω₀ (.inr ⟨q, hq⟩)
  simp only [TauCeti.Probability.quadraticSum_def, uOf] at hω₀_q
  exact ⟨fun t ↦ gluedWienerProcess t.toNNReal ω₀,
    hasPathwiseQuadVarAlong_of_ae_clipped_quadraticSum
    (continuous_gluedWienerProcess ω₀) hg_mono hg_zero hg_last hg_mesh hδ hω₀_T
    (fun q hq ↦ hω₀_q q (by simpa using hq))⟩

/-- Smooth identity trajectory `id` on `[0, 1]` has zero pathwise quadratic variation
(`StieltjesFunction.const ℝ 0`) along `uniformGrid 1`. -/
theorem hasPathwiseQuadVarAlong_id_const_zero :
    HasPathwiseQuadVarAlong id (StieltjesFunction.const ℝ 0) 0 1 atTop (uniformGrid 1) := by
  have hzero : HasPathwiseQuadVarAlong (0 : ℝ → ℝ) (StieltjesFunction.const ℝ 0) 0 1 atTop
      (uniformGrid 1) :=
    hasPathwiseQuadVarAlong_iff.mpr
      ⟨continuousOn_const, continuousOn_const,
        ⟨monotone_uniformGrid zero_le_one, uniformGrid_zero_index 1, uniformGrid_last 1⟩,
        ⟨fun m ↦ (1 / 2 : ℝ) ^ m, fun m i ↦ (uniformGrid_succ_sub_castSucc 1 m i).trans_le
          (one_div_pow (2 : ℝ) m).symm.le,
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)⟩,
        fun _ _ ↦ by
          rw [StieltjesFunction.measure_const, Measure.restrict_zero, integral_zero_measure]
          exact tendsto_const_nhds.congr fun _ ↦ (sum_eq_zero fun _ _ ↦ by simp).symm⟩
  simpa only [zero_add] using hzero.add_of_boundedVariationOn zero_le_one
    continuousOn_id (BoundedVariationOn.id_Icc 0 1)

/-- **Negative witness**: the smooth identity trajectory `id` on `[0, 1]` does NOT have pathwise
quadratic variation `StieltjesFunction.id` along `uniformGrid 1`. -/
theorem not_hasPathwiseQuadVarAlong_id_id :
    ¬ HasPathwiseQuadVarAlong id StieltjesFunction.id 0 1 atTop (uniformGrid 1) := by
  intro hid
  have h1 := hid.tendsto_covariationSum_self zero_le_one
  have h0 := hasPathwiseQuadVarAlong_id_const_zero.tendsto_covariationSum_self zero_le_one
  simp only [StieltjesFunction.id_apply, id_eq, sub_zero, StieltjesFunction.const_apply,
    sub_self] at h1 h0
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

end Witnesses

end ProbabilityTheory

end
