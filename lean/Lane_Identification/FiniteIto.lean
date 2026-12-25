module

public import Lane_Identification.LocalAverages
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic

@[expose] public section

/-!
# From the paper lagged sums on [0,T] to the half-line Itô calculus and back

The horizon convention is flat continuation of the **state**, zero
continuation of the coefficients, and Brownian continuation of the
driver. No integrability in expectation is imposed here.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal

namespace LSV.Identification

variable {S : Basis} {T : ℝ} {t : ℝ≥0} {A H W X : Proc S ℝ} {x : ℝ}
    {A' H' X' : ℝ≥0 → Expanded S → ℝ}

/-- The finite-horizon Itô equation with arbitrary drift. -/
def FiniteEquation (S : Basis) (T : ℝ) (X W A H : Proc S ℝ) : Prop :=
  (∀ᵐ ω ∂S.P, Integrable (fun t => A t ω) (dt T)) ∧
  (∀ᵐ ω ∂S.P, Integrable (fun t => (H t ω)^2) (dt T)) ∧
  ∀ t ∈ Icc 0 T, TendstoInMeasure S.P
      (fun n ω => itoSum (fun s => H s ω) (fun s => W s ω) t n) atTop
      (fun ω => X t ω - X 0 ω - ∫ s, A s ω ∂dt t)

/-- A fixed-horizon lift has no increment past T. -/
def Lifted (T : ℝ) (A : Proc S ℝ) (A' : ℝ≥0 → Expanded S → ℝ) : Prop :=
  ∀ᵐ p ∂productP S, ∀ s : ℝ≥0, A' s p = if (s:ℝ) ≤ T then A s p.1 else 0

lemma lifted_square (h : Lifted T H H') :
    Lifted T (S := S) (fun t ω => H t ω ^ 2) (fun t p => H' t p ^ 2) := by
  filter_upwards [h] with p hp s
  simp only [hp]
  split_ifs <;> simp

lemma lifted_on (h : Lifted T A A') :
    ∀ᵐ p ∂productP S, ∀ s ∈ Ioc 0 T, A' s.toNNReal p = A s p.1 := by
  filter_upwards [h] with p hp s hs
  rw [hp,Real.coe_toNNReal s hs.1.le,ite_eq_left hs.2]

lemma lifted_integrable (h : Lifted T A A') (hi : ∀ᵐ ω ∂S.P, Integrable (fun t => A t ω) (dt T)) :
    ∀ᵐ p ∂productP S, ∀ u : ℝ≥0, IntegrableOn (fun s => A' s p) (Ioc 0 u) nnvolume := by
  filter_upwards [h,Measure.quasiMeasurePreserving_fst.ae hi] with p hp ha u
  have ht : Integrable (fun s => if s ≤ T then A s p.1 else 0) (dt u) := by
    change Integrable ((Iic T).indicator (fun s => A s p.1)) (dt u)
    rw [integrable_indicator_iff measurableSet_Iic,IntegrableOn,dt,
      Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioc_inter_Iic]
    exact ha.mono_measure (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right (inf_le_right)))
  rw [IntegrableOn, ← timeMeasure_eq_restrict]
  exact ((time_coe u).integrable_comp_of_integrable ht).congr
    (Eventually.of_forall fun s => (hp s).symm)

lemma lifted_integrable_back (hT : 0 ≤ T) (h : Lifted T A A')
    (hi : ∀ᵐ p ∂productP S, ∀ u : ℝ≥0, IntegrableOn (fun s => A' s p) (Ioc 0 u) nnvolume) :
    ∀ᵐ ω ∂S.P, Integrable (fun t => A t ω) (dt T) := by
  apply project_ae.mp
  filter_upwards [lifted_on h,hi] with p hp ha
  have hm := time_nn T.toNNReal
  rw [Real.coe_toNNReal _ hT, timeMeasure_eq_restrict] at hm
  exact (hm.integrable_comp_of_integrable (ha T.toNNReal)).congr
    ((ae_restrict_mem measurableSet_Ioc).mono hp)

lemma lifted_local (hh : IsStronglyPredictable (productF S T) H')
    (h : Lifted T H H') (hi : ∀ᵐ ω ∂S.P, Integrable (fun t => H t ω ^ 2) (dt T)) :
    LocallyBrownianIntegrable (productF S T) (productP S) H' := by
  refine ⟨hh,?_⟩
  filter_upwards [lifted_integrable (lifted_square h) hi] with p hp u
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def,memLp_two_iff_integrable_sq]
  · exact hp u
  exact ((hh.mono (productF S T).predictable_le_prod).measurable.comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable

lemma lifted_integral (h : Lifted T A A') (u : ℝ≥0) :
    (fun p => ∫ s in Ioc 0 u, A' s p ∂nnvolume) =ᵐ[productP S]
    (fun p => ∫ s, A s p.1 ∂dt (clamp T u)) := by
  filter_upwards [h] with p hp
  have he : (fun s : ℝ≥0 => A' s p) = fun s : ℝ≥0 =>
      ((Iic T).indicator (fun s => A s p.1)) (s:ℝ) := funext hp
  rw [he,time_integral ((Iic T).indicator (fun s => A s p.1)) u,
    integral_indicator measurableSet_Iic,dt,Measure.restrict_restrict measurableSet_Iic,
    inter_comm,Ioc_inter_Iic]
  rfl

lemma local_flat (hT : 0 ≤ T) (hw : IsBrownian S T W)
    (hi : LocallyBrownianIntegrable (productF S T) (productP S) H')
    (h : Lifted T H H') (t : ℝ≥0) :
    (driver_brownian hT hw).localItoIntegral H' t =ᵐ[productP S]
      (driver_brownian hT hw).localItoIntegral H' (min t T.toNNReal) := by
  let F := productF S T
  have hstop := isStoppingTime_const F T.toNNReal
  let hW := driver_brownian hT hw
  have hc := driver_cont hT hw
  have he := hW.localItoIntegral_congr_indist hc hi (hi.ite_le hstop).isStronglyPredictable
    (by
      intro u
      filter_upwards [h] with p hp
      apply Eventually.of_forall
      intro s
      simp only [WithTop.coe_le_coe]
      split_ifs with hs
      · rfl
      rw [hp,ite_eq_right]
      simpa [← NNReal.coe_le_coe,Real.coe_toNNReal _ hT] using hs)
  have hz := he.trans (hW.localItoIntegral_ite_le_indist hc hi hstop)
  filter_upwards [hz] with p hp
  rw [hp t]
  rcases le_total t T.toNNReal with ht|ht
  · rw [min_eq_left ht,stoppedProcess_eq_of_le (τ := fun _ : Expanded S => (T.toNNReal : WithTop ℝ≥0)) (WithTop.coe_le_coe.mpr ht)]
  rw [min_eq_right ht,stoppedProcess_eq_of_ge (τ := fun _ : Expanded S => (T.toNNReal : WithTop ℝ≥0)) (WithTop.coe_le_coe.mpr ht)]
  rfl

lemma half_of_finite (hT : 0 ≤ T) (hw : IsBrownian S T W) (he : FiniteEquation S T X W A H)
    (hp : IsStronglyPredictable (productF S T) X')
    (hc : ∀ᵐ p ∂productP S, Continuous (fun t => X' t p))
    (hx : X' ≡ᵐ[productP S] freeze T X)
    (ha : IsStronglyPredictable (productF S T) A') (hla : Lifted T A A')
    (hh : IsStronglyPredictable (productF S T) H') (hlh : Lifted T H H') :
    IsItoProcess (productF S T) (driver T W) (productP S) X' A' H' := by
  have ia := lifted_integrable hla he.1
  have ih := lifted_local hh hlh he.2.1
  have hb := driver_brownian hT hw
  have hd := driver_cont hT hw
  refine ⟨hb,hd,hp,hc,ha,ia,ih,(indist_iff_forall_ae_eq hc ?_).mpr ?_⟩
  · filter_upwards [ia,hb.ae_continuous_localItoIntegral hd ih] with p ha' hc'
    exact (continuous_const.add (continuous_integral_Ioc_of_forall_integrable ha')).add hc'
  intro t
  let u := min t T.toNNReal
  have hu : (u:ℝ) = clamp T t := by simp [u,clamp,Real.coe_toNNReal _ hT]
  have ht : (u:ℝ) ∈ Icc 0 T := hu ▸ clamp_mem hT t
  have hz := (lag_iff_local hT hw ht.2 (t := u) ih (lifted_on hlh) _).mp
    (he.2.2 _ ht)
  filter_upwards [hx, hz, local_flat hT hw ih hlh t,lifted_integral hla t] with p h1 h2 h3 h4
  change hb.localItoIntegral H' u p = X u p.1 - X 0 p.1 - ∫ s, A s p.1 ∂dt u at h2
  rw [hu] at h2
  rw [h1 t,h1 0,h3,h4,h2]
  simp only [freeze,show clamp T 0 = 0 from min_eq_left hT]
  ring

lemma finite_of_half (hT : 0 ≤ T) (hw : IsBrownian S T W)
    (he : IsItoProcess (productF S T) (driver T W) (productP S) X' A' H')
    (hx : X' ≡ᵐ[productP S] freeze T X) (ha : Lifted T A A') (hh : Lifted T H H') :
    FiniteEquation S T X W A H := by
  have hi := he.locallyBrownianIntegrable_diff
  refine ⟨lifted_integrable_back hT ha he.ae_integrableOn_drift,
    lifted_integrable_back hT (lifted_square hh) ?_,?_⟩
  · filter_upwards [hi.ae_memLp] with p hp t
    have h := hp t
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] at h
    exact h.integrable_sq
  rintro t ht
  obtain ⟨u,rfl⟩ := NNReal.range_coe.ge (show t ∈ Ici (0:ℝ) from ht.1)
  apply (lag_iff_local hT hw ht.2 (t := u) hi (lifted_on hh) _).mpr
  filter_upwards [he.eq_indist,hx,lifted_integral ha u] with p h1 h2 h3
  have h := h1 u
  rw [h2 u,h2 0,h3] at h
  simp only [freeze,show clamp T 0 = 0 from min_eq_left hT,
    show clamp T u = u from min_eq_left ht.2] at h
  change he.isFilteredPreBrownian.localItoIntegral H' u p =
    X u p.1 - X 0 p.1 - ∫ s, A s p.1 ∂dt u
  linarith

variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {Z : Proc S E} {V : ℝ≥0 → Expanded S → E}
  {a : ℝ × E → ℝ}

def takeRate {Ω E : Type} (T : ℝ) (a : ℝ × E → ℝ) (V : ℝ≥0 → Ω → E)
    (s : ℝ≥0) (p : Ω) := if (s:ℝ) ≤ T then a (s,V s p) else 0

omit [SecondCountableTopology E] in
lemma takeRate_predictable (ha : Measurable a)
    (hp : IsStronglyPredictable (productF S T) V) :
    IsStronglyPredictable (productF S T) (takeRate T a V) := by
  have hm : Measurable[(productF S T).predictable]
      (fun p : ℝ≥0 × Expanded S => a (p.1,V p.1 p.2)) :=
    ha.comp ((NNReal.continuous_coe.measurable.comp
      (productF S T).measurable_fst_predictable).prodMk hp.measurable)
  exact hm.isStronglyPredictable_ite_zero (P := fun t => (t:ℝ) ≤ T)
    (measurableSet_Iic.preimage NNReal.continuous_coe.measurable)

omit [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma takeRate_lifted (hv : V ≡ᵐ[productP S] freeze T Z) (a : ℝ × E → ℝ) :
    Lifted T (S := S) (fun t ω => a (t,Z t ω)) (takeRate T a V) := by
  filter_upwards [hv] with p hp s
  unfold takeRate
  split_ifs with h
  · rw [hp]
    simp only [freeze,clamp,min_eq_left h]
  rfl

/-- Lift an SDE with Borel state-dependent coefficients onto the product
without a predictability assumption on the given path representatives. -/
theorem FiniteEquation.half [CompleteSpace E] {z : E} {g : ℝ × E → ℝ}
    (hT : 0 ≤ T) (hw : IsBrownian S T W) (hx : Paths S T X x) (hz : Paths S T Z z)
    (ha : Measurable a) (hg : Measurable g)
    (he : FiniteEquation S T X W (fun t ω => a (t,Z t ω)) (fun t ω => g (t,Z t ω))) :
    ∃ X' A' H' : ℝ≥0 → Expanded S → ℝ,
      IsItoProcess (productF S T) (driver T W) (productP S) X' A' H' ∧
      X' ≡ᵐ[productP S] freeze T X ∧
      Lifted T (S := S) (fun t ω => a (t,Z t ω)) A' ∧
      Lifted T (S := S) (fun t ω => g (t,Z t ω)) H' := by
  obtain ⟨V,hv,_,hv'⟩ := predictable_copy hT hz
  obtain ⟨X',hp,hc,hx'⟩ := predictable_copy hT hx
  have hla := takeRate_lifted hv' a
  have hlg := takeRate_lifted hv' g
  exact ⟨X',_,_,half_of_finite hT hw he hp hc hx'
    (takeRate_predictable ha hv) hla (takeRate_predictable hg hv) hlg,hx',hla,hlg⟩


/-- Log-forward form of the drift. -/
lemma finite_of_scalar (h : ScalarEquation S T x X W H) :
    FiniteEquation S T X W (fun t ω => -(H t ω)^2 / 2) H := by
  refine ⟨h.finite.mono fun ω hω => hω.neg.div_const 2,h.finite,fun t ht => ?_⟩
  refine TendstoInMeasure.congr_right ?_ (h.equation t ht)
  filter_upwards [h.paths.starts] with ω hω
  rw [hω,integral_div, integral_neg]
  ring

lemma scalar_of_finite (hx : Paths S T X x)
    (h : FiniteEquation S T X W (fun t ω => -(H t ω)^2 / 2) H) :
    ScalarEquation S T x X W H := by
  refine ⟨hx,h.2.1,fun t ht => ?_⟩
  refine TendstoInMeasure.congr_right ?_ (h.2.2 t ht)
  filter_upwards [hx.starts] with ω hω
  rw [hω,integral_div, integral_neg]
  ring

end LSV.Identification
