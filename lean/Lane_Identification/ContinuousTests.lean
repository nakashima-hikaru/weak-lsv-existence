module

public import Lane_Identification.Reblock
public import Lane_Identification.Perturbation
public import LSV.GridJointEval

@[expose] public section

/-!
# §8. Continuity of the fixed coarse tests at continuous paths

The law lives on D × Z. Only the evaluations of the prescribed factor
and driver at the fixed finitely many dates must be continuous on Z.
Time integration is applied before taking the expectation; no Skorokhod
representation or common probability space is required.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open scoped ENNReal BoundedContinuousFunction unitInterval

namespace LSV.Identification

open GridStop (moving_eval joint_eval_measurable jointLaw)

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z]
    {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {ρ C B t : ℝ} {N : ℕ}

abbrev JointSpace (Z : Type*) := SkorokhodD01 × Z

def StableTest (F : JointSpace Z → ℝ) : Prop :=
  Measurable F ∧ ∀ w : JointSpace Z, Continuous w.1 → ∀ x : ℕ → JointSpace Z,
    Tendsto x atTop (𝓝 w) → Tendsto (fun n => F (x n)) atTop (𝓝 (F w))

variable {F H : JointSpace Z → ℝ}

omit [BorelSpace Z] [SecondCountableTopology Z] in
lemma StableTest.add (hf : StableTest F) (hh : StableTest H) :
    StableTest (fun w => F w + H w) :=
  ⟨hf.1.add hh.1,fun w hw x hx => (hf.2 w hw x hx).add (hh.2 w hw x hx)⟩

omit [BorelSpace Z] [SecondCountableTopology Z] in
lemma StableTest.sub (hf : StableTest F) (hh : StableTest H) :
    StableTest (fun w => F w - H w) :=
  ⟨hf.1.sub hh.1,fun w hw x hx => (hf.2 w hw x hx).sub (hh.2 w hw x hx)⟩

omit [BorelSpace Z] [SecondCountableTopology Z] in
lemma StableTest.mul (hf : StableTest F) (hh : StableTest H) :
    StableTest (fun w => F w * H w) :=
  ⟨hf.1.mul hh.1,fun w hw x hx => (hf.2 w hw x hx).mul (hh.2 w hw x hx)⟩

omit [BorelSpace Z] [SecondCountableTopology Z] in
lemma StableTest.sq (hf : StableTest F) :
    StableTest (fun w => F w ^ 2) :=
  ⟨hf.1.pow_const 2,fun w hw x hx => (hf.2 w hw x hx).pow _⟩

omit [BorelSpace Z] [SecondCountableTopology Z] in
lemma StableTest.finite {f : ℕ → JointSpace Z → ℝ} (hf : ∀ i < N, StableTest (f i)) :
    StableTest (fun w => ∑ i ∈ Finset.range N, f i w) := by
  refine ⟨Finset.measurable_fun_sum _ fun i hi => (hf _ (Finset.mem_range.mp hi)).1,?_⟩
  intro w hw x hx
  exact tendsto_finsetSum _ fun _ hi => (hf _ (Finset.mem_range.mp hi)).2 w hw x hx

omit [BorelSpace Z] [SecondCountableTopology Z] in
lemma StableTest.integrate (t : ℝ) (f : JointSpace Z × ℝ → ℝ)
    (hm : Measurable f) (hf : ∀ s, StableTest (fun w => f (w,s)))
    (hb : ∀ p, |f p| ≤ C) :
    StableTest (fun w => ∫ s in Ioc 0 t, f (w,s)) := by
  refine ⟨(hm.stronglyMeasurable.integral_prod_right').measurable,?_⟩
  intro w hw x hx
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · exact fun n => Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hb _
  · exact Eventually.of_forall fun s => (hf s).2 w hw x hx

def readU (s : ℝ) (w : JointSpace Z) : ℝ :=
  w.1 (projIcc 0 1 zero_le_one s)

omit [BorelSpace Z] [SecondCountableTopology Z] in
lemma read_stable (s : ℝ) : StableTest (readU (Z := Z) s) := by
  refine ⟨(SkorokhodD01.measurable_eval _).comp measurable_fst,?_⟩
  intro w hw x hx
  exact moving_eval hw.continuousAt hx.fst_nhds tendsto_const_nhds

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
lemma read_meas : Measurable (fun p : JointSpace Z × ℝ => readU p.2 p.1) :=
  joint_eval_measurable.comp (measurable_fst.fst.prodMk
    ((show Continuous (projIcc (0:ℝ) 1 zero_le_one) from continuous_projIcc).measurable.comp measurable_snd))

def watch (y : ℝ → Z → E) (q : ℝ × ℝ × E →ᵇ ℝ) (ρ : ℝ) (k : ℕ)
    (w : JointSpace Z) := q (node ρ k,readU (node ρ k) w,y (node ρ k) w.2)

def partialPay (y : ℝ → Z → E) (W : ℝ → Z → ℝ)
    (q : ℝ × ℝ × E →ᵇ ℝ) (ρ : ℝ) (N : ℕ) (t : ℝ) (w : JointSpace Z) :=
  (readU t w - readU 0 w) -
    summed (fun s w => W s w.2) (watch y q ρ) ρ N w

variable {y : ℝ → Z → E} {W : ℝ → Z → ℝ} (q : ℝ × ℝ × E →ᵇ ℝ)

omit [SecondCountableTopology Z] in
lemma watch_stable (hy : ∀ s, Continuous (y s)) (ρ : ℝ) (k : ℕ) :
    StableTest (watch y q ρ k) := by
  have hh := read_stable (Z := Z) (node ρ k)
  refine ⟨q.continuous.measurable.comp (measurable_const.prodMk
    (hh.1.prodMk ((hy _).measurable.comp measurable_snd))),?_⟩
  intro w hw x hx
  exact (q.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
    ((hh.2 w hw x hx).prodMk_nhds (((hy _).tendsto _).comp hx.snd_nhds)))

omit [SecondCountableTopology Z] in
lemma partialPay_stable (hy : ∀ s, Continuous (y s)) (hW : ∀ s, Continuous (W s))
    (ρ : ℝ) (N : ℕ) (t : ℝ) :
    StableTest (partialPay y W q ρ N t) := by
  have hw (s : ℝ) : StableTest (fun w : JointSpace Z => W s w.2) :=
    ⟨(hW s).measurable.comp measurable_snd,fun _ _ _ hx => ((hW s).tendsto _).comp hx.snd_nhds⟩
  apply StableTest.sub ((read_stable _).sub (read_stable _))
  exact StableTest.finite (f := fun k w => watch y q ρ k w *
    (W (node ρ (k+1)) w.2 - W (node ρ k) w.2))
    (fun k _ => (watch_stable q hy ρ k).mul ((hw _).sub (hw _)))

omit [SecondCountableTopology Z] in
lemma watch_tile (hy : ∀ s, Continuous (y s)) (ρ : ℝ) (N : ℕ) (s : ℝ) :
    StableTest (fun w => tiled (watch y q ρ) ρ N (w,s)) := by
  unfold tiled stair
  apply StableTest.finite (f := fun k w => (Lag.B ρ k).indicator
    (fun _ => watch y q ρ k w) s)
  intro k _
  by_cases h : s ∈ Lag.B ρ k
  · simp only [indicator_of_mem h]
    exact watch_stable q hy ρ k
  · simp only [indicator_of_notMem h]
    exact ⟨measurable_const,fun _ _ _ _ => tendsto_const_nhds⟩

def rateAt (ℓ : ℝ × ℝ × Z →ᵇ ℝ) (p : JointSpace Z × ℝ) :=
  ℓ (p.2,readU p.2 p.1,p.1.2)

def rootAt (ℓ : ℝ × ℝ × Z →ᵇ ℝ) (p : JointSpace Z × ℝ) :=
  √(min 1 (max (1-readU p.2 p.1) 0) * rateAt ℓ p)

variable (ℓ : ℝ × ℝ × Z →ᵇ ℝ)

lemma rateAt_meas : Measurable (rateAt ℓ) :=
  ℓ.continuous.measurable.comp (measurable_snd.prodMk
    (read_meas.prodMk measurable_fst.snd))

lemma rateAt_test (s : ℝ) : StableTest (fun w => rateAt ℓ (w,s)) := by
  refine ⟨(rateAt_meas ℓ).comp (measurable_id.prodMk measurable_const),?_⟩
  intro w hw x hx
  exact (ℓ.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
    (((read_stable s).2 w hw x hx).prodMk_nhds hx.snd_nhds))

omit [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
lemma rateAt_bound (p : JointSpace Z × ℝ) : |rateAt ℓ p| ≤ ‖ℓ‖ :=
  (Real.norm_eq_abs _).ge.trans (ℓ.norm_coe_le_norm _)

lemma rootAt_meas : Measurable (rootAt ℓ) :=
  (Measurable.mul
    (measurable_const.min ((measurable_const.sub read_meas).max measurable_const))
    (rateAt_meas ℓ)).sqrt

lemma rootAt_test (s : ℝ) : StableTest (fun w => rootAt ℓ (w,s)) := by
  refine ⟨(rootAt_meas ℓ).comp (measurable_id.prodMk measurable_const),?_⟩
  intro w hw x hx
  have h := (read_stable s).2 w hw x hx
  have h1 := (rateAt_test ℓ s).2 w hw x hx
  have h0 := tendsto_const_nhds (f := atTop (α := ℕ)) (x := (0:ℝ))
  have hc := tendsto_const_nhds (f := atTop (α := ℕ)) (x := (1:ℝ))
  exact ((hc.min ((hc.sub h).max h0)).mul h1).sqrt

omit [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
lemma rootAt_bound (p : JointSpace Z × ℝ) : |rootAt ℓ p| ≤ √‖ℓ‖ := by
  unfold rootAt
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_sqrt (le_trans (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (rateAt_bound ℓ p)) (le_min zero_le_one (le_max_right _ _))) ?_)
  exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)

lemma score_test (hy : ∀ s, Continuous (y s)) (hW : ∀ s, Continuous (W s))
    (ρ : ℝ) (N : ℕ) (t B : ℝ) :
    StableTest (fun w => min ((bill t (partialPay y W q ρ N t) (rateAt ℓ) w)^2) B) := by
  have h1 := partialPay_stable q hy hW ρ N t
  have h2 := StableTest.integrate t (rateAt ℓ) (rateAt_meas ℓ) (rateAt_test ℓ) (rateAt_bound ℓ)
  have h3 := (h1.add h2).sq
  exact ⟨h3.1.min measurable_const,fun w hw x hx => (h3.2 w hw x hx).min tendsto_const_nhds⟩

omit [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma watch_bound (y : ℝ → Z → E) (hρ : 0 ≤ ρ) (N : ℕ) (p : JointSpace Z × ℝ) :
    |tiled (watch y q ρ) ρ N p| ≤ ‖q‖ :=
  tiled_bound hρ (norm_nonneg _) (fun _ _ _ => (Real.norm_eq_abs _).ge.trans
    (q.norm_coe_le_norm _)) p

omit [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma energy_pointwise_bound (y : ℝ → Z → E) (hρ : 0 ≤ ρ) (N : ℕ)
    (p : JointSpace Z × ℝ) :
    |(rootAt ℓ p - tiled (watch y q ρ) ρ N p)^2| ≤ (√‖ℓ‖ + ‖q‖)^2 := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((abs_sub _ _).trans (add_le_add (rootAt_bound ℓ p) (watch_bound q y hρ N p))) 2

lemma energy_test (hy : ∀ s, Continuous (y s)) (hρ : 0 ≤ ρ) (N : ℕ) (t : ℝ) :
    StableTest (fun w => ∫ s in Ioc 0 t,
      (rootAt ℓ (w,s) - tiled (watch y q ρ) ρ N (w,s))^2) :=
  StableTest.integrate t (fun p => (rootAt ℓ p - tiled (watch y q ρ) ρ N p)^2)
    (((rootAt_meas ℓ).sub (tiled_meas ρ (fun k _ => (watch_stable q hy ρ k).1))).pow_const 2)
    (fun s => ((rootAt_test ℓ s).sub (watch_tile q hy ρ N s)).sq)
    (energy_pointwise_bound q ℓ y hρ N)

end LSV.Identification
