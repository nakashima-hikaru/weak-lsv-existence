module

public import Lane_Identification.MovingEndpoint

@[expose] public section

/-!
# §8. The bounded coordinate equation on the limiting basis

Only dyadic endpoint estimates for bounded caps are used. The compensator's
continuity follows from Fubini; there is no global square moment assumption
on the compensator. The filtration here is the given one throughout.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open scoped ENNReal BoundedContinuousFunction

namespace LSV.Identification

variable {S : Basis} {T t K : ℝ} {W M U : Proc S ℝ} {u : ℝ}
  {E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {Y : Proc S E} {y : E}
  {D : ℝ × ℝ × E → ℝ}

def LagEquation (S : Basis) (T : ℝ) (W M H : Proc S ℝ) : Prop :=
  Integrable (fun p : ℝ × S.Ω => (H p.1 p.2)^2) ((dt T).prod S.P) ∧
  ∀ t ∈ Icc 0 T, MemLp (M t) 2 S.P ∧
    Tendsto (fun n => ∫ ω, (itoSum (fun s => H s ω) (fun s => W s ω) t n - M t ω)^2 ∂S.P)
      atTop (𝓝 0) ∧
    TendstoInMeasure S.P
      (fun n ω => itoSum (fun s => H s ω) (fun s => W s ω) t n) atTop (M t)

lemma itoSum_zero (f W : ℝ → ℝ) (n : ℕ) : itoSum f W 0 n = 0 := by
  simp [itoSum]

theorem general_dynamics [CompleteSpace E] {g : ℝ × E → ℝ}
    (hy : Paths S T Y y) (hW : IsBrownian S T W) (hg : Measurable g)
    (hi : MemLp (Function.uncurry (observed Y g)) 2 (clock S.P T))
    (hm : ∀ s ∈ Icc 0 T, Measurable (M s))
    (hm' : ∀ᵐ ω ∂S.P, ContinuousOn (fun r => M r ω) (Icc 0 T))
    (h0 : ∀ ω, M 0 ω = 0) (hK : 0 ≤ K)
    (hb : ∀ s, DyadicEnd T s → SquareTests S W Y g s K (M s)) :
    LagEquation S T W M (fun s ω => g (s,Y s ω)) := by
  refine ⟨hi.integrable_sq.swap,fun s hs => ?_⟩
  rcases hs.1.eq_or_lt with he|hp
  · subst s
    have he' : M 0 = fun _ => 0 := funext h0
    simp only [itoSum_zero,he',sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,integral_zero]
    exact ⟨memLp_const _,tendsto_const_nhds,
      tendstoInMeasure_of_tendsto_ae (fun n => aestronglyMeasurable_const)
        (Eventually.of_forall fun ω => tendsto_const_nhds)⟩
  have hi' : MemLp (Function.uncurry (observed Y g)) 2 (clock S.P s) :=
    hi.mono_measure (Measure.prod_mono (le_refl S.P) (Measure.restrict_mono_set volume
      (show Ioc (0:ℝ) s ⊆ Ioc 0 T from Ioc_subset_Ioc_right hs.2)))
  exact identify_at_time hW hy hg hp hs.2 hi' (hm _ hs) hK
    (SquareTests.of_dyadic hp hs.2 hy hW hg hi hm hm' hb)

def state (U : Proc S ℝ) (Y : Proc S E) : Proc S (ℝ × E) :=
  fun s ω => (U s ω,Y s ω)

omit [BorelSpace E] [SecondCountableTopology E] in
theorem state_paths (hu : Paths S T U u) (hy : Paths S T Y y) :
    Paths S T (state U Y) (u,y) where
  joint := hu.joint.prodMk hy.joint
  adapted t ht := (hu.adapted t ht).prodMk (hy.adapted t ht)
  starts := by
    filter_upwards [hu.starts,hy.starts] with ω h1 h2
    simp [state,h1,h2]
  paths := by
    filter_upwards [hu.paths,hy.paths] with ω h1 h2
    exact h1.prodMk h2

def boundedSigma (D : ℝ × ℝ × E → ℝ) (p : ℝ × ℝ × E) : ℝ := √((1-p.2.1) * D p)

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] in
lemma boundedSigma_meas (hD : Measurable D) : Measurable (boundedSigma D) :=
  ((measurable_const.sub measurable_snd.fst).mul hD).sqrt

def rate (D : ℝ × ℝ × E → ℝ) (U : Proc S ℝ) (Y : Proc S E) : Proc S ℝ :=
  fun s ω => D (s,U s ω,Y s ω)

def compensated (D : ℝ × ℝ × E → ℝ) (U : Proc S ℝ) (Y : Proc S E) : Proc S ℝ :=
  fun t ω => U t ω - U 0 ω + ∫ s in Ioc 0 t, rate D U Y s ω

omit [BorelSpace E] [SecondCountableTopology E] in
lemma compensated_meas (hu : Paths S T U u) (hy : Paths S T Y y)
    (hD : Measurable D) (t : ℝ) : Measurable (compensated D U Y t) := by
  have hm (s : ℝ) : Measurable (U s) := hu.joint.comp (measurable_const.prodMk measurable_id)
  exact ((hm t).sub (hm 0)).add
    (((observed_meas (state_paths hu hy) hD).stronglyMeasurable.integral_prod_right'
       (ν := volume.restrict (Ioc 0 t))).measurable)

omit [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma compensated_cont (hu : Paths S T U u)
    (hi : Integrable (Function.uncurry (rate D U Y)) ((dt T).prod S.P)) :
    ∀ᵐ ω ∂S.P, ContinuousOn (fun s => compensated D U Y s ω) (Icc 0 T) := by
  unfold dt at hi
  filter_upwards [hu.paths,hi.prod_left_ae] with ω hc hr
  have hcc : IntegrableOn (fun s => rate D U Y s ω) (Icc 0 T) volume := by
    rwa [IntegrableOn,← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact (hc.sub continuousOn_const).add (intervalIntegral.continuousOn_primitive hcc)

omit [BorelSpace E] [SecondCountableTopology E] in
lemma sigma_two (hu : Paths S T U u) (hy : Paths S T Y y)
    (hD : Measurable D)
    (hi : Integrable (Function.uncurry (rate D U Y)) ((dt T).prod S.P))
    (hu' : ∀ᵐ p : ℝ × S.Ω ∂(dt T).prod S.P, U p.1 p.2 ∈ Icc 0 1)
    (hd' : ∀ᵐ p : ℝ × S.Ω ∂(dt T).prod S.P, 0 ≤ rate D U Y p.1 p.2) :
    MemLp (Function.uncurry (observed (state U Y) (boundedSigma D))) 2 (clock S.P T) := by
  unfold dt at hi hu' hd'
  let f := Function.uncurry (observed (state U Y) (boundedSigma D))
  have hm : Measurable f := observed_meas (state_paths hu hy) (boundedSigma_meas hD)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have him : Integrable (fun p : ℝ × S.Ω => (f p.swap)^2)
      ((volume.restrict (Ioc 0 T)).prod S.P) := by
    refine hi.mono' ((hm.comp measurable_swap).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hu',hd'] with p hp h
    change ‖√((1 - U p.1 p.2) * rate D U Y p.1 p.2) ^ 2‖ ≤ rate D U Y p.1 p.2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
      Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hp.2) h)]
    exact mul_le_of_le_one_left h (sub_le_self _ hp.1)
  exact him.swap

/-- The bounded-coordinate SDE at every time, with genuinely previous-interval
Itô sums and mean-square convergence. No square integrability of the density
D itself is needed. -/
theorem bounded_dynamics [CompleteSpace E] (hu : Paths S T U u) (hy : Paths S T Y y)
    (hW : IsBrownian S T W) (hD : Measurable D)
    (hi : Integrable (Function.uncurry (rate D U Y)) ((dt T).prod S.P))
    (hu' : ∀ᵐ p : ℝ × S.Ω ∂(dt T).prod S.P, U p.1 p.2 ∈ Icc 0 1)
    (hd' : ∀ᵐ p : ℝ × S.Ω ∂(dt T).prod S.P, 0 ≤ rate D U Y p.1 p.2)
    (hK : 0 ≤ K)
    (hb : ∀ s, DyadicEnd T s → SquareTests S W (state U Y) (boundedSigma D) s K
      (compensated D U Y s)) :
    LagEquation S T W (compensated D U Y)
      (fun s ω => √((1 - U s ω) * rate D U Y s ω)) := by
  exact general_dynamics (state_paths hu hy) hW (boundedSigma_meas hD)
    (sigma_two hu hy hD hi hu' hd') (fun s _ => compensated_meas hu hy hD s)
    (compensated_cont hu hi) (by simp [compensated]) hK hb

end LSV.Identification
