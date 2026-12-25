module

public import Lane_Identification.GridAdapter
public import LSV.SegmentEstimate
public import LSV.SegmentImmersion
public import Mathlib.Probability.ConditionalExpectation

@[expose] public section

/-!
# §6 to §8. Normal grid moments and cross tests from the final tape law

The raw delayed past at a boundary can be smaller than the past on the
tape. We only use inclusion, by conditioning a second time. In particular
the terminal coupling is never promoted to a pathwise identity.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open scoped ENNReal unitInterval

namespace LSV.Identification

open LSV.Glue

section Pull

variable {Ω : Type*} {F G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {c : ℝ}

lemma pull_cond (h : F ≤ G) (hG : G ≤ m) (he : P[X | G] =ᵐ[P] P[Y | G]) :
    P[X | F] =ᵐ[P] P[Y | F] :=
  (condExp_condExp_of_le h hG).symm.trans
    ((condExp_congr_ae he).trans (condExp_condExp_of_le h hG))

lemma pull_const (h : F ≤ G) (hG : G ≤ m) (he : P[X | G] =ᵐ[P] fun _ => c) :
    P[X | F] =ᵐ[P] fun _ => c := by
  have hh := condExp_congr_ae (m := F) he
  rw [condExp_const (h.trans hG)] at hh
  exact (condExp_condExp_of_le h hG).symm.trans hh

lemma pull_le (h : F ≤ G) (hG : G ≤ m) (he : ∀ᵐ ω ∂P, P[X | G] ω ≤ c) :
    ∀ᵐ ω ∂P, P[X | F] ω ≤ c := by
  have hh := condExp_mono (m := F) integrable_condExp (integrable_const c) he
  rw [condExp_const (h.trans hG)] at hh
  filter_upwards [hh,condExp_condExp_of_le (μ := P) (f := X) h hG] with ω hω hω'
  rw [← hω']
  exact hω
end Pull

variable {B E H S ι : Type*} [mB : MeasurableSpace B] [mE : MeasurableSpace E]
  [MeasurableSpace H] [MeasurableSpace S] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [Fintype ι] [StandardBorelSpace S] [Nonempty S]
  (p : Policy B E H S ι) {n : ℕ} {h δ κ : ℝ}

def segmentShock (h : ℝ) (n : ℕ) (ω : Space B H S) := √h * p.Z n ω

lemma segment_mark_meas (n : ℕ) : Measurable (p.increment n) :=
  ((mark_meas (p.family n) ((p.label_meas n).comp (p.view_meas n))
    (p.Z_meas n)).comp measurable_fst).comp (stepView_meas p.blank n)

lemma segment_gaussian (hn : n < p.schedule.steps) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1)) :
    Integrable (f ∘ p.Z n) p.full ∧
    p.full[f ∘ p.Z n | p.past n] =ᵐ[p.full] fun _ => ∫ z, f z ∂gaussianReal 0 1 := by
  let Q := (p.schedule.base : Measure B)
  let z := p.schedule.shock n
  have hz : MeasurePreserving z Q (gaussianReal 0 1) := p.schedule.normal_law n hn
  have hzi := (hz.integrable_comp hf.aestronglyMeasurable).mpr hi
  have hp : MeasurePreserving Prod.fst p.full Q := p.run_base _
  refine ⟨(hp.integrable_comp hzi.aestronglyMeasurable).mpr hzi,?_⟩
  have h1 := p.base_grid hn.le (hf.comp hz.measurable) hzi
  have h2 := condExp_indep_eq (measurable_iff_comap_le.mp hz.measurable)
    (measurable_iff_comap_le.mp (p.schedule.history_meas n))
    (hf.comp (comap_measurable z)).stronglyMeasurable (p.schedule.independent n hn).symm
  have h3 : (∫ b, (f ∘ z) b ∂Q) = ∫ r, f r ∂gaussianReal 0 1 := by
    rw [← hz.map_eq,integral_map hz.measurable.aemeasurable hf.aestronglyMeasurable]
    rfl
  rw [h3] at h2
  exact h1.trans (hp.quasiMeasurePreserving.ae h2)

lemma segment_shock_moments (hn : n < p.schedule.steps) (hh : 0 ≤ h) :
    MemLp (segmentShock p h n) 2 p.full ∧
    p.full[segmentShock p h n | p.past n] =ᵐ[p.full] 0 ∧
    p.full[fun ω => (segmentShock p h n ω)^2 | p.past n] =ᵐ[p.full] fun _ => h := by
  have hid : MemLp (fun z : ℝ => z) 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal' 2 (by norm_num)
  have hc := hid.const_mul (√h)
  have h1 := segment_gaussian p hn (f := fun z => √h*z)
    (measurable_const.mul measurable_id) (hc.integrable (by norm_num))
  have h2 := segment_gaussian p hn (f := fun z => (√h*z)^2)
    ((measurable_const.mul measurable_id).pow_const 2) hc.integrable_sq
  have hsecond : (∫ z, z^2 ∂gaussianReal 0 1) = 1 := by
    simpa using centered_second 0 1 zero_le_one
  have he : (∫ z, (√h*z)^2 ∂gaussianReal 0 1) = h := by
    simp_rw [mul_pow,Real.sq_sqrt hh]
    rw [integral_const_mul,hsecond,mul_one]
  rw [integral_const_mul,integral_id_gaussianReal,mul_zero] at h1
  rw [he] at h2
  exact ⟨(memLp_two_iff_integrable_sq h1.1.aestronglyMeasurable).2 h2.1,h1.2,h2.2⟩

/-- A row-dependent test only needs integrability under its own row.
This is important for testing the product of the martingale increment
and the terminal mark: no conditional fourth moment is needed. -/
theorem segment_by_row (hn : n < p.schedule.steps)
    (ψ : ι → ℝ × S → ℝ) (hψ : ∀ i, Measurable (ψ i))
    (hi : ∀ i, Integrable (ψ i) (p.family n i : Measure (ℝ × S))) :
    let f := fun ω : Space B H S => ψ (p.row n ω) (p.increment n ω,ω.2.2 n)
    Integrable f p.full ∧ p.full[f | p.past n] =ᵐ[p.full]
      (fun ω => ∫ z, ψ (p.row n ω) z ∂(p.family n (p.row n ω) : Measure (ℝ × S))) := by
  let V := p.view n ∘ (Prod.fst : Space B H S × S → _)
  let L := p.label n ∘ p.view n
  let W := p.observedPair n
  have hL : Measurable L := (p.label_meas n).comp (p.view_meas n)
  have hV : Measurable V := (p.view_meas n).comp measurable_fst
  have hW : Measurable W :=
    ((mark_meas (p.family n) hL (p.Z_meas n)).comp measurable_fst).prodMk measurable_snd
  let K := append (p.family n) hL (p.Z_meas n)
  let Q := (p.run n : Measure (Space B H S))
  let R := Q ⊗ₘ K
  let f := fun z => ψ (p.label n (V z)) (W z)
  let c := fun i => ∫ z, ψ i z ∂(p.family n i : Measure (ℝ × S))
  have hh : RowMean R V (p.label n) f c := by
    intro i A hA hrow
    have ha : (R.restrict (V ⁻¹' A)).map W = Q (p.view n ⁻¹' A) •
        (p.family n i : Measure (ℝ × S)) :=
      past_rowLaw (p.family n) hL (p.view_meas n) (p.run_normal hn)
        (p.fresh hn le_rfl) hA (fun ω h => hrow (p.view n ω) h)
    have hb : R (V ⁻¹' A) = Q (p.view n ⁻¹' A) :=
      (retain_old Q K).measure_preimage (p.view_meas n hA).nullMeasurableSet
    have hc : Integrable (ψ i) ((R.restrict (V ⁻¹' A)).map W) := by
      rw [ha]
      exact (hi i).smul_measure (measure_ne_top _ _)
    have he : f =ᵐ[R.restrict (V ⁻¹' A)] (fun z => ψ i (W z)) := by
      filter_upwards [ae_restrict_mem (hV hA)] with z hz
      exact congrArg (fun j => ψ j (W z)) (hrow _ hz)
    refine ⟨(hc.comp_measurable hW).congr he.symm,?_⟩
    rw [integral_congr_ae he,← integral_map hW.aemeasurable (hψ i).aestronglyMeasurable,ha,
      integral_smul_measure,smul_eq_mul,hb]
  exact (hh.pullback hV (p.projects hn)).conditional (p.observed_meas n) (p.label_meas n)

abbrev tapeBorel (B H S : Type*) [MeasurableSpace B] [MeasurableSpace H]
    [MeasurableSpace S] : MeasurableSpace (Space B H S) := inferInstance

/-- Equality of the auxiliary cross and bracket means, row by row,
becomes the required equality against every delayed-past test. -/
theorem segment_means {F : MeasurableSpace (Space B H S)}
    (hle : F ≤ p.past n) (hn : n < p.schedule.steps)
    {X Y : Space B H S → ℝ} (ψ χ : ι → ℝ × S → ℝ)
    (hψ : ∀ i, Measurable (ψ i)) (hχ : ∀ i, Measurable (χ i))
    (hi : ∀ i, Integrable (ψ i) (p.family n i : Measure (ℝ × S)))
    (hj : ∀ i, Integrable (χ i) (p.family n i : Measure (ℝ × S)))
    (he : ∀ i, (∫ z, ψ i z ∂(p.family n i : Measure (ℝ × S))) =
               ∫ z, χ i z ∂(p.family n i : Measure (ℝ × S)))
    (hx : ∀ᵐ ω ∂p.full, X ω = ψ (p.row n ω) (p.increment n ω,ω.2.2 n))
    (hy : ∀ᵐ ω ∂p.full, Y ω = χ (p.row n ω) (p.increment n ω,ω.2.2 n)) :
    p.full[X | F] =ᵐ[p.full] p.full[Y | F] := by
  let _ : MeasurableSpace (Space B H S) := tapeBorel B H S
  have h1 := (segment_by_row p hn ψ hψ hi).2
  have h2 := (segment_by_row p hn χ hχ hj).2
  apply pull_cond hle (measurable_iff_comap_le.mp (p.observed_meas n))
  refine (condExp_congr_ae hx).trans (h1.trans ?_)
  refine EventuallyEq.trans ?_ (h2.symm.trans (condExp_congr_ae (EventuallyEq.symm hy)))
  exact Eventually.of_forall fun ω => he (p.row n ω)

variable {ℱ : Filtration I (inferInstance : MeasurableSpace (Space B H S))}
  {U : Space B H S → SkorokhodD01} {N : ℕ}

/-- On the §6 tape, only the one-step terminal approximation and the
auxiliary mixed moments remain to be supplied alongside Dynamics. -/
theorem fine_of_policy (D : GridStop.Dynamics p.full ℱ U)
    (hh : 0 ≤ h) (hN : node h N ≤ 1) (hsteps : N ≤ p.schedule.steps)
    (hpast : ∀ k < N, ℱ (stamp h k) ≤ p.past k)
    (hy : ∀ k < N, Measurable[ℱ (stamp h (k+1))] (p.Z k))
    (herr : ∀ k < N, Integrable (p.error k h) p.full ∧
      ∀ᵐ ω ∂p.full, p.full[p.error k h | p.past k] ω ≤ h*δ^2)
    (hcross : ∀ k < N,
      p.full[blockInc D.M h k * p.increment k | p.past k] =ᵐ[p.full]
        p.full[fun ω => ∫ r in Ioc (node h k) (node h (k+1)),
          activeRoot κ (D.a ω r) | p.past k]) :
    FineMoments p.full (gridPast ℱ hh) (blockInc D.M h) (segmentShock p h) p.increment
      (Function.uncurry D.a) h N δ κ := by
  have hm (k : ℕ) : p.past k ≤ (inferInstance : MeasurableSpace (Space B H S)) :=
    measurable_iff_comap_le.mp (p.observed_meas _)
  have hg (k : ℕ) (hk : k < N) := segment_shock_moments p (hk.trans_le hsteps) hh
  exact fine_of_dynamics D hh hN (fun k hk => measurable_const.mul (hy k hk))
    (fun k hk => (hg k hk).1)
    (fun k hk => pull_const (hpast k hk) (hm k) (c := 0) (hg k hk).2.1)
    (fun k hk => pull_const (hpast k hk) (hm k) (hg k hk).2.2)
    (fun k _ => segment_mark_meas p k) (fun k hk => (herr k hk).1)
    (fun k hk => pull_le (hpast k hk) (hm k) (herr k hk).2)
    (fun k hk => pull_cond (hpast k hk) (hm k) (hcross k hk))

end LSV.Identification
