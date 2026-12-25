module

public import Lane_Identification.Crossings
public import LSV.Coordinates

@[expose] public section

/-!
# The inverse logistic change, including simultaneous nonattainment

The regularized test 1/(1+δ−u), δ>0, replaces the stopped singular test.
Its drift has the favorable sign everywhere up to and including u=1.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal

namespace LSV.Identification

open LSV.Coordinates

def barrier (ε u : ℝ) := 1/(1+ε-u)

lemma barrier_meas (ε : ℝ) : Measurable (barrier ε) :=
  measurable_const.div (measurable_const.sub measurable_id)

lemma barrier_smooth (ε : ℝ) : ContDiffOn ℝ 2 (barrier ε) (Iio (1+ε)) :=
  contDiffOn_const.div (contDiffOn_const.sub contDiffOn_id) (fun _ h => (sub_pos.mpr h).ne')

lemma barrier_d1 {ε u : ℝ} (h : u < 1+ε) :
    deriv (barrier ε) u = 1/(1+ε-u)^2 := by
  have hd := (hasDerivAt_const u (1:ℝ)).div ((hasDerivAt_id' u).const_sub (1+ε))
    (sub_pos.mpr h).ne'
  change deriv ((fun _ : ℝ => (1:ℝ)) / fun v => 1+ε-v) u = _
  rw [hd.deriv]
  ring

lemma barrier_d2 {ε u : ℝ} (h : u < 1+ε) :
    deriv (deriv (barrier ε)) u = 2/(1+ε-u)^3 := by
  have he : deriv (barrier ε) =ᶠ[𝓝 u] fun v => 1/(1+ε-v)^2 :=
    (eventually_lt_nhds h).mono fun _ h' => barrier_d1 h'
  have hd := (hasDerivAt_const u (1:ℝ)).div
    (((hasDerivAt_id' u).const_sub (1+ε)).fun_pow 2) (pow_ne_zero 2 (sub_pos.mpr h).ne')
  rw [he.deriv_eq]
  change deriv ((fun _ : ℝ => (1:ℝ)) / fun v => (1+ε-v)^2) u = _
  rw [hd.deriv]
  have := sub_pos.mpr h
  norm_num
  field_simp

lemma barrier_drift {ε u d : ℝ} (h : u ≤ 1) (he : 0 < ε) (hd : 0 ≤ d) :
    deriv (barrier ε) u * -d + (1/2)*deriv (deriv (barrier ε)) u * (√((1-u)*d))^2 ≤ 0 := by
  have hp : u < 1+ε := by linarith
  rw [barrier_d1 hp,barrier_d2 hp,Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr h) hd)]
  have := sub_pos.mpr hp
  field_simp
  nlinarith

lemma inv_meas : Measurable invPhi :=
  (measurable_id.div (measurable_const.sub measurable_id)).log

lemma inv_smooth : ContDiffOn ℝ 2 invPhi (Ioo 0 1) := by
  have h : ContDiffOn ℝ 2 spot (Ioo 0 1) :=
    contDiffOn_id.div (contDiffOn_const.sub contDiffOn_id) fun _ h => (sub_pos.mpr h.2).ne'
  exact h.log (fun _ h => (div_pos h.1 (sub_pos.mpr h.2)).ne')

lemma inv_d1 {u : ℝ} (h : u ∈ Ioo (0:ℝ) 1) :
    deriv invPhi u = 1/(u*(1-u)) := by
  have h1 := h.1
  have h2 := sub_pos.mpr h.2
  have hd : HasDerivAt spot _ u := (hasDerivAt_id' u).div
    ((hasDerivAt_id' u).const_sub 1) h2.ne'
  unfold invPhi
  rw [(hd.log (div_pos h1 h2).ne').deriv]
  unfold spot
  field_simp
  ring

lemma inv_d2 {u : ℝ} (h : u ∈ Ioo (0:ℝ) 1) :
    deriv (deriv invPhi) u = (2*u-1)/(u^2*(1-u)^2) := by
  have he : deriv invPhi =ᶠ[𝓝 u] fun v => 1/(v*(1-v)) :=
    Eventually.mono (isOpen_Ioo.mem_nhds h) fun _ h' => inv_d1 h'
  have hd := (hasDerivAt_const u (1:ℝ)).div
    ((hasDerivAt_id' u).mul ((hasDerivAt_id' u).const_sub 1)) (mul_pos h.1 (sub_pos.mpr h.2)).ne'
  rw [he.deriv_eq]
  change deriv ((fun _ : ℝ => (1:ℝ)) / ((fun v => v) * fun v => 1-v)) u = _
  rw [hd.deriv]
  simp only [Pi.mul_apply]
  ring

def inverseSigma (u d : ℝ) := √(d/(u^2*(1-u)))

lemma inv_coefficients {u d : ℝ} (h : u ∈ Ioo (0:ℝ) 1) (hd : 0 ≤ d) :
    deriv invPhi u * -d + (1/2)*deriv (deriv invPhi) u * (√((1-u)*d))^2 =
        -(inverseSigma u d)^2/2 ∧
    deriv invPhi u * √((1-u)*d) = inverseSigma u d := by
  have hu := h.1
  have hp := sub_pos.mpr h.2
  have hn : 0 ≤ d/(u^2*(1-u)) := by positivity
  rw [inv_d1 h, inv_d2 h, Real.sq_sqrt (mul_nonneg hp.le hd)]
  unfold inverseSigma
  rw [Real.sq_sqrt hn]
  constructor
  · field_simp
    ring
  rw [← Real.sqrt_sq (show 0 ≤ 1/(u*(1-u)) * √((1-u)*d) by positivity),
    mul_pow,Real.sq_sqrt (mul_nonneg hp.le hd)]
  congr 1
  field_simp

variable {S : Basis} {T x : ℝ} {U W d : Proc S ℝ}

lemma closed_strip (hT : 0 ≤ T) (hu : Paths S T U x)
    (hm : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂S.P, U t ω ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ ω ∂S.P, ∀ t ∈ Icc 0 T, U t ω ∈ Icc (0:ℝ) 1 := by
  let _ : Nonempty (Icc (0:ℝ) T) := ⟨⟨T,hT,le_rfl⟩⟩
  obtain ⟨q,hq⟩ := TopologicalSpace.exists_dense_seq (Icc (0:ℝ) T)
  filter_upwards [hu.paths,ae_all_iff.mpr (fun n => hm _ (q n).property)] with ω hc hh t ht
  exact hq.induction_on (p := fun s => U s ω ∈ Icc (0:ℝ) 1) ⟨t,ht⟩
    (isClosed_Icc.preimage hc.domRestrict) fun n => Ioo_subset_Icc_self (hh n)

def BoundedLift (S : Basis) (T : ℝ) (U W d : Proc S ℝ) : Prop :=
  LiftIto S T U W (fun t ω => -d t ω) (fun t ω => √((1-U t ω)*d t ω))

theorem nonattainment (hT : 0 ≤ T) (hu : Paths S T U x) (h0 : x < 1)
    (he : BoundedLift S T U W d)
    (hd : ∀ᵐ ω ∂S.P, ∀ᵐ s ∂dt T, 0 ≤ d s ω)
    (hm : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂S.P, U t ω ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ ω ∂S.P, ∀ t ∈ Icc 0 T, U t ω ∈ Ioo (0:ℝ) 1 := by
  have hs := closed_strip hT hu hm
  unfold BoundedLift at he
  have hl := he.superOn hT hu
    (hd.mono fun _ h => h.mono fun _ h' => neg_nonpos.mpr h')
    (hs.mono fun _ h t ht => (h _ ht).1)
  have hp := strictly_positive hu hl hT ((hm T ⟨hT,le_rfl⟩).mono fun _ h => h.1)
  have hh : ∀ᵐ ω ∂S.P, ∀ t ∈ Icc 0 T, U t ω < 1 := by
    refine below_one hu hT h0 (hs.mono fun _ h t ht => (h _ ht).2) ?_
    intro ε hε
    have hm' : ∀ᵐ ω ∂S.P, ∀ t ∈ Icc 0 T, U t ω ∈ Iio (1+ε) :=
      hs.mono fun _ h t ht => lt_of_le_of_lt (h t ht).2 (lt_add_of_pos_right _ hε)
    have hf := map_paths hu (barrier_smooth ε).continuousOn (barrier_meas ε) hm'
    refine (he.comp hT isOpen_Iio (barrier_smooth ε) (barrier_meas ε) hm').superOn hT hf ?_ ?_
    · filter_upwards [hs,hd] with ω h1 h2
      filter_upwards [h2,ae_restrict_mem measurableSet_Ioc] with t ht h
      exact barrier_drift (h1 t ⟨h.1.le,h.2⟩).2 hε ht
    exact hm'.mono fun _ h t ht => one_div_nonneg.mpr (sub_nonneg.mpr (h t ht).le)
  filter_upwards [hp,hh] with ω hl' hh' t ht
  exact ⟨hl' t ht,hh' t ht⟩

def inverse (U : Proc S ℝ) : Proc S ℝ := fun t ω => invPhi (U t ω)

theorem inverse_equation (hT : 0 ≤ T) (hu : Paths S T U (phi x))
    (hw : IsBrownian S T W) (he : BoundedLift S T U W d)
    (hd : ∀ᵐ ω ∂S.P, ∀ᵐ s ∂dt T, 0 ≤ d s ω)
    (hm : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂S.P, U t ω ∈ Ioo (0:ℝ) 1) :
    ScalarEquation S T x (inverse U) W (fun t ω => inverseSigma (U t ω) (d t ω)) := by
  have hp := nonattainment hT hu (interior x).2 he hd hm
  have hx := map_paths hu inv_smooth.continuousOn inv_meas hp
  rw [left_inv] at hx
  unfold BoundedLift at he
  have hi := (he.comp hT isOpen_Ioo inv_smooth inv_meas hp).toFinite hT hw
  refine scalar_of_finite hx (hi.congr ?_ ?_)
  · filter_upwards [hp,hd] with ω h1 h2
    filter_upwards [h2,ae_restrict_mem measurableSet_Ioc] with t ht h
    exact (inv_coefficients (h1 t ⟨h.1.le,h.2⟩) ht).1
  filter_upwards [hp,hd] with ω h1 h2
  filter_upwards [h2,ae_restrict_mem measurableSet_Ioc] with t ht h
  exact (inv_coefficients (h1 t ⟨h.1.le,h.2⟩) ht).2

variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E] {Y : Proc S E} {y : E} {D : ℝ × ℝ × E → ℝ}

lemma lift_of_lag (hT : 0 ≤ T) (hu : Paths S T U x) (hy : Paths S T Y y)
    (hw : IsBrownian S T W) (hD : Measurable D)
    (hi : Integrable (Function.uncurry (rate D U Y)) ((dt T).prod S.P))
    (he : LagEquation S T W (compensated D U Y)
      (fun s ω => √((1-U s ω)*rate D U Y s ω))) :
    BoundedLift S T U W (rate D U Y) := by
  refine FiniteEquation.half hT hw hu (state_paths hu hy)
    (a := fun p => -D p) hD.neg (g := boundedSigma D) (boundedSigma_meas hD) ?_
  have hs := he.1
  unfold dt at hi hs
  refine ⟨hi.prod_left_ae.mono fun ω hω => hω.neg,hs.prod_left_ae,fun t ht => ?_⟩
  refine TendstoInMeasure.congr_right ?_ (he.2 t ht).2.2
  apply Eventually.of_forall
  intro ω
  change U t ω - U 0 ω + (∫ s in Ioc 0 t, rate D U Y s ω) =
    U t ω - U 0 ω - ∫ s in Ioc 0 t, -rate D U Y s ω
  rw [integral_neg,sub_neg_eq_add]

/-- Every-time log equation from the dyadic endpoint tests. -/
theorem scalar_of_square {K : ℝ} (hT : 0 ≤ T) (hu : Paths S T U (phi x)) (hy : Paths S T Y y)
    (hw : IsBrownian S T W) (hD : Measurable D)
    (hi : Integrable (Function.uncurry (rate D U Y)) ((dt T).prod S.P))
    (hd : ∀ᵐ p : ℝ × S.Ω ∂(dt T).prod S.P, 0 ≤ rate D U Y p.1 p.2)
    (hm : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂S.P, U t ω ∈ Ioo (0:ℝ) 1)
    (hK : 0 ≤ K)
    (hb : ∀ s, DyadicEnd T s → SquareTests S W (state U Y) (boundedSigma D) s K
      (compensated D U Y s)) :
    ScalarEquation S T x (inverse U) W (fun t ω => inverseSigma (U t ω) (rate D U Y t ω)) := by
  have hn : ∀ᵐ p : ℝ × S.Ω ∂(dt T).prod S.P, U p.1 p.2 ∈ Icc (0:ℝ) 1 := by
    unfold dt
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (closed_strip hT hu hm),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with p h1 h2
    exact h1 _ ⟨h2.1.le,h2.2⟩
  have he := bounded_dynamics hu hy hw hD hi hn hd hK hb
  apply inverse_equation hT hu hw (lift_of_lag hT hu hy hw hD hi he) _ hm
  unfold dt at hd ⊢
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hd)

end LSV.Identification
