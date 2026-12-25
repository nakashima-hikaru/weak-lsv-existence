module

public import Lane_Identification.Dissipative

@[expose] public section

/-!
# Finite-horizon Itô chain rule and the supermartingale test
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal

namespace LSV.Identification

variable {S : Basis} {T : ℝ} {X W A H : Proc S ℝ} {x : ℝ}

/-- Concrete realization on the deterministic-horizon extension. -/
def LiftIto (S : Basis) (T : ℝ) (X W A H : Proc S ℝ) : Prop :=
  ∃ X' A' H' : ℝ≥0 → Expanded S → ℝ,
      IsItoProcess (productF S T) (driver T W) (productP S) X' A' H' ∧
      X' ≡ᵐ[productP S] freeze T X ∧ Lifted T A A' ∧ Lifted T H H'

theorem LiftIto.toFinite (hT : 0 ≤ T) (hw : IsBrownian S T W)
    (h : LiftIto S T X W A H) : FiniteEquation S T X W A H := by
  obtain ⟨_,_,_,hp,hx,ha,hi⟩ := h
  exact finite_of_half hT hw hp hx ha hi

theorem LiftIto.comp (hT : 0 ≤ T) (h : LiftIto S T X W A H)
    {f : ℝ → ℝ} {U : Set ℝ} (hu : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hm : Measurable f) (hxu : ∀ᵐ ω ∂S.P, ∀ s ∈ Icc 0 T, X s ω ∈ U) :
    LiftIto S T (fun t ω => f (X t ω)) W
      (fun t ω => deriv f (X t ω) * A t ω + (1/2) * deriv (deriv f) (X t ω) * (H t ω)^2)
      (fun t ω => deriv f (X t ω) * H t ω) := by
  obtain ⟨X',A',H',hp,hx,ha,hi⟩ := h
  have hv : ∀ᵐ p ∂productP S, ∀ t, X' t p ∈ U := by
    filter_upwards [hx,Measure.quasiMeasurePreserving_fst.ae hxu] with p h1 h2 t
    rw [h1]
    exact h2 _ (clamp_mem hT t)
  refine ⟨_,_,_,hp.comp_contDiffOn hu hf hm hv,?_,?_,?_⟩
  · filter_upwards [hx] with p h1 t
    exact congrArg f (h1 t)
  · filter_upwards [hx,ha,hi] with p h1 h2 h3 t
    simp only [h1,h2,h3,freeze,clamp]
    split_ifs with ht
    · rw [min_eq_left ht]
    ring
  filter_upwards [hx,hi] with p h1 h2 t
  simp only [h1,h2,freeze,clamp]
  split_ifs with ht
  · rw [min_eq_left ht]
  ring

lemma lifted_nonpos {A' : ℝ≥0 → Expanded S → ℝ} (ha : Lifted T A A')
    (han : ∀ᵐ ω ∂S.P, ∀ᵐ s ∂dt T, A s ω ≤ 0) :
    ∀ᵐ p ∂productP S, ∀ t : ℝ≥0, ∀ᵐ s ∂nnvolume.restrict (Ioc 0 t), A' s p ≤ 0 := by
  filter_upwards [ha,Measure.quasiMeasurePreserving_fst.ae han] with p hp hn t
  have hs : ∀ᵐ s ∂dt t, (if s ≤ T then A s p.1 else 0) ≤ 0 := by
    have hh : ∀ᵐ s ∂(dt t).restrict (Iic T), A s p.1 ≤ 0 := by
      rw [dt,Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioc_inter_Iic]
      exact ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right inf_le_right)) hn
    filter_upwards [(ae_restrict_iff' measurableSet_Iic).mp hh] with s hs
    split_ifs with htle
    · exact hs htle
    exact le_rfl
  rw [← timeMeasure_eq_restrict]
  filter_upwards [(time_coe t).quasiMeasurePreserving.ae hs] with s h
  rw [hp]
  exact h

theorem LiftIto.superOn (hT : 0 ≤ T) (hx : Paths S T X x)
    (h : LiftIto S T X W A H)
    (ha : ∀ᵐ ω ∂S.P, ∀ᵐ s ∂dt T, A s ω ≤ 0)
    (hn : ∀ᵐ ω ∂S.P, ∀ s ∈ Icc 0 T, 0 ≤ X s ω) : SuperOn S T X := by
  obtain ⟨X',A',H',hp,hx',ha',hi'⟩ := h
  refine super_on hT hx hp hx' (lifted_nonpos ha' ha) ?_
  filter_upwards [hx',Measure.quasiMeasurePreserving_fst.ae hn] with p h1 h2 s
  rw [h1]
  exact h2 _ (clamp_mem hT s)

lemma map_paths (hx : Paths S T X x) {f : ℝ → ℝ} {U : Set ℝ}
    (hf : ContinuousOn f U) (hm : Measurable f)
    (hu : ∀ᵐ ω ∂S.P, ∀ s ∈ Icc 0 T, X s ω ∈ U) :
    Paths S T (fun t ω => f (X t ω)) (f x) where
  joint := hm.comp hx.joint
  adapted t ht := hm.comp (hx.adapted t ht)
  starts := hx.starts.mono fun _ h => congrArg f h
  paths := by
    filter_upwards [hx.paths,hu] with ω hc hh
    exact hf.comp hc hh

theorem FiniteEquation.congr (h : FiniteEquation S T X W A H)
    {L G : Proc S ℝ} (ha : ∀ᵐ ω ∂S.P, ∀ᵐ s ∂dt T, A s ω = L s ω)
    (hg : ∀ᵐ ω ∂S.P, ∀ᵐ s ∂dt T, H s ω = G s ω) :
    FiniteEquation S T X W L G := by
  refine ⟨?_,?_,fun t ht => ?_⟩
  · filter_upwards [h.1,ha] with ω hi he
    exact hi.congr he
  · filter_upwards [h.2.1,hg] with ω hi he
    exact hi.congr (he.mono fun _ h => congrArg (· ^ 2) h)
  have hle : dt t ≤ dt T := Measure.restrict_mono_set volume (Ioc_subset_Ioc_right ht.2)
  refine TendstoInMeasure.congr_right ?_ (TendstoInMeasure.congr_left ?_ (h.2.2 t ht))
  · filter_upwards [ha] with ω he
    exact congrArg (_ - ·) (integral_congr_ae (ae_mono hle he))
  intro n
  filter_upwards [hg] with ω he
  exact itoSum_congr ht.1 (ae_mono hle he) (fun _ _ => rfl) n

lemma scalar_congr {G : Proc S ℝ} (h : ScalarEquation S T x X W H)
    (hg : ∀ᵐ (p : ℝ × S.Ω) ∂(dt T).prod S.P, H p.1 p.2 = G p.1 p.2) :
    ScalarEquation S T x X W G := by
  unfold dt at hg
  have he : ∀ᵐ ω ∂S.P, ∀ᵐ s ∂dt T, H s ω = G s ω :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg)
  exact scalar_of_finite h.paths ((finite_of_scalar h).congr
    (he.mono fun _ h1 => h1.mono fun _ h2 => congrArg (fun x : ℝ => -x^2/2) h2) he)

theorem exp_super_of_lift (hT : 0 ≤ T) (hx : Paths S T X x)
    (h : LiftIto S T X W (fun t ω => -(H t ω)^2 / 2) H) :
    ForwardSuper S T X := by
  have hu : ∀ᵐ ω ∂S.P, ∀ s ∈ Icc 0 T, X s ω ∈ (univ : Set ℝ) :=
    Eventually.of_forall fun _ _ _ => mem_univ _
  have he := h.comp hT isOpen_univ (Real.contDiff_exp (n := 2)).contDiffOn
    Real.continuous_exp.measurable hu
  refine he.superOn hT (map_paths hx Real.continuous_exp.continuousOn
    Real.continuous_exp.measurable hu) ?_
    (Eventually.of_forall fun _ _ _ => (Real.exp_pos _).le)
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
    simp only [Real.deriv_exp]
    exact le_of_eq (by ring)

/-- Forward-supermartingale assertion for both the market and calibrated
equations, without a bound on the (non-logarithmic) price. -/
theorem scalar_super {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] {Z : Proc S E} {z : E} {g : ℝ × E → ℝ}
    (hT : 0 ≤ T) (hw : IsBrownian S T W) (hz : Paths S T Z z)
    (hg : Measurable g)
    (he : ScalarEquation S T x X W (fun t ω => g (t,Z t ω))) :
    ForwardSuper S T X :=
  exp_super_of_lift hT he.paths (H := fun t ω => g (t,Z t ω))
    ((finite_of_scalar he).half hT hw he.paths hz
      (a := fun p => -(g p)^2/2) ((hg.pow_const 2).neg.div_const 2) hg)

theorem market_super {d r : ℕ} {D : Data d r} (M : Market D) :
    ForwardSuper M.S D.T M.X :=
  scalar_super D.hT.le M.noise M.equation.paths D.cm M.equation

end LSV.Identification
