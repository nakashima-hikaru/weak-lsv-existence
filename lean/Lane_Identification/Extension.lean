module

public import Lane_Identification.ProductIncrement
public import PaperLib.Probability.FunctionalLimit.Donsker
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.Process.Predictable.Basic

@[expose] public section

/-!
# A half-line Brownian motion extending the actual finite one

Only the time AFTER T is supplied by the independent Wiener space.  At
every s ≤ T the entire original filtration is retained, and the extended
driver agrees pointwise with the original. No completed-filtration
hypothesis is imposed on the limiting basis.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace LSV.Identification

abbrev TailSpace := ℕ → C(unitInterval,ℝ)
abbrev Expanded (S : Basis) := S.Ω × TailSpace
abbrev productP (S : Basis) : Measure (Expanded S) := S.P.prod stdWienerInfinitePi

def tailF : Filtration ℝ≥0 (inferInstance : MeasurableSpace TailSpace) :=
  Filtration.natural gluedWienerProcess
    (fun t => (measurable_gluedWienerProcess t).stronglyMeasurable)

lemma tail_brownian : IsFilteredPreBrownianReal tailF gluedWienerProcess stdWienerInfinitePi :=
  isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural _

def clamp (T : ℝ) (s : ℝ≥0) : ℝ := min (s:ℝ) T
def extra (T : ℝ) (s : ℝ≥0) : ℝ≥0 := ((s:ℝ)-T).toNNReal

variable {S : Basis} {T : ℝ} {s t : ℝ≥0}

lemma clamp_mono (T : ℝ) : Monotone (clamp T) :=
  fun _ _ h => min_le_min (NNReal.coe_le_coe.mpr h) le_rfl

lemma extra_mono (T : ℝ) : Monotone (extra T) :=
  fun _ _ h => Real.toNNReal_mono (sub_le_sub_right (NNReal.coe_le_coe.mpr h) _)

lemma clamp_mem (hT : 0 ≤ T) (s : ℝ≥0) : clamp T s ∈ Icc 0 T :=
  ⟨le_min s.coe_nonneg hT,min_le_right _ _⟩

lemma clamp_extra (T : ℝ) (s : ℝ≥0) : clamp T s + extra T s = (s:ℝ) := by
  unfold clamp extra
  rcases le_total (s:ℝ) T with h|h
  · rw [min_eq_left h,Real.toNNReal_of_nonpos (sub_nonpos.mpr h), NNReal.coe_zero,add_zero]
  rw [min_eq_right h,Real.coe_toNNReal _ (sub_nonneg.mpr h), add_sub_cancel]

lemma clock_plus (T : ℝ) (hst : s ≤ t) :
    (clamp T t - clamp T s).toNNReal + (extra T t - extra T s) = t-s := by
  apply NNReal.eq
  rw [NNReal.coe_add,NNReal.coe_sub (extra_mono T hst),NNReal.coe_sub hst,
    Real.coe_toNNReal _ (sub_nonneg.mpr (clamp_mono T hst))]
  linarith [clamp_extra T t,clamp_extra T s]

def productF (S : Basis) (T : ℝ) : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Expanded S)) :=
  ⟨fun t => (S.F (clamp T t)).prod (tailF (extra T t)),
    fun _ _ h => MeasurableSpace.prod_mono
      (S.F.mono (clamp_mono T h)) (tailF.mono (extra_mono T h)),
    fun _ => MeasurableSpace.prod_mono (S.F.le _) (tailF.le _)⟩

/-- Flat continuation for state processes, NOT the Brownian driver. -/
def freeze {E : Type} (T : ℝ) (X : Proc S E) (s : ℝ≥0) (p : Expanded S) : E :=
  X (clamp T s) p.1

def driver (T : ℝ) (W : Proc S ℝ) (s : ℝ≥0) (p : Expanded S) : ℝ :=
  freeze T W s p + gluedWienerProcess (extra T s) p.2

variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {X : Proc S E} {x : E} {W : Proc S ℝ}

lemma driver_on (W : Proc S ℝ) (ht : (t:ℝ) ≤ T) (p : Expanded S) :
    driver T W t p = W t p.1 := by
  simp [driver,freeze,clamp,min_eq_left ht,extra,Real.toNNReal_of_nonpos
    (sub_nonpos.mpr ht),gluedWienerProcess_zero]

omit [BorelSpace E] [SecondCountableTopology E] in
lemma freeze_adapted (hT : 0 ≤ T) (hx : Paths S T X x) :
    Adapted (productF S T) (freeze T X) := fun t =>
  (hx.adapted _ (clamp_mem hT t)).comp (@measurable_fst _ _ (S.F (clamp T t)) (tailF (extra T t)))

omit [BorelSpace E] [SecondCountableTopology E] in
lemma freeze_cont (hT : 0 ≤ T) (hx : Paths S T X x) :
    ∀ᵐ p ∂productP S, Continuous (fun t => freeze T X t p) := by
  have hc : Continuous (clamp T) := NNReal.continuous_coe.min continuous_const
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx.paths] with p h
  exact h.comp_continuous hc (clamp_mem hT)

lemma driver_adapted (hT : 0 ≤ T) (hw : IsBrownian S T W) :
    Adapted (productF S T) (driver T W) := fun t =>
  (freeze_adapted hT hw.1 t).add ((tail_brownian.adapted _).comp
    (@measurable_snd _ _ (S.F (clamp T t)) (tailF (extra T t))))

lemma driver_cont (hT : 0 ≤ T) (hw : IsBrownian S T W) :
    ∀ᵐ p ∂productP S, Continuous (fun t => driver T W t p) := by
  have he : Continuous (extra T) := continuous_real_toNNReal.comp (NNReal.continuous_coe.sub continuous_const)
  filter_upwards [freeze_cont hT hw.1] with p hp
  exact hp.add ((continuous_gluedWienerProcess p.2).comp he)

lemma driver_fresh (hT : 0 ≤ T) (hw : IsBrownian S T W) (hst : s ≤ t) :
    Fresh (productP S) (productF S T s) (driver T W t - driver T W s)
      (gaussianReal 0 (t-s)) := by
  have hf := brownian_fresh hw (clamp_mem hT s).1 (clamp_mono T hst) (clamp_mem hT t).2
  have he := extra_mono T hst
  have hm := (measurable_gluedWienerProcess (extra T t)).sub
    (measurable_gluedWienerProcess (extra T s))
  have hg := fresh_of_indep hm (hasLaw_sub_gluedWienerProcess he) (tail_brownian.indep_sub he)
  have h := hf.prod_add hg (S.F.le _) (tailF.le _)
    ((hw.1.joint.comp (measurable_const.prodMk measurable_id)).sub
      (hw.1.joint.comp (measurable_const.prodMk measurable_id))) hm
  rw [gaussianReal_conv_gaussianReal,add_zero,clock_plus T hst] at h
  have hh : driver T W t - driver T W s = fun p : Expanded S =>
      (W (clamp T t) - W (clamp T s)) p.1 +
        (gluedWienerProcess (extra T t) - gluedWienerProcess (extra T s)) p.2 := by
    ext p
    simp only [driver,freeze,Pi.sub_apply]
    ring
  rw [hh]
  exact h

theorem driver_brownian (hT : 0 ≤ T) (hw : IsBrownian S T W) :
    IsFilteredPreBrownianReal (productF S T) (driver T W) (productP S) := by
  have ha := driver_adapted hT hw
  refine ha.isFilteredPreBrownianReal ?_ (fun s t hst =>
    (driver_fresh hT hw hst).hasLaw
      ((ha.measurable (i := t)).sub (ha.measurable (i := s))))
    (fun _ _ hst => (driver_fresh hT hw hst).indep)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hw.1.starts] with p h
  rw [driver_on W (show ((0:ℝ≥0):ℝ) ≤ T from hT)]
  exact h

theorem predictable_copy [CompleteSpace E] (hT : 0 ≤ T) (hx : Paths S T X x) :
    ∃ X' : ℝ≥0 → Expanded S → E,
      IsStronglyPredictable (productF S T) X' ∧
      (∀ᵐ p ∂productP S, Continuous (fun t => X' t p)) ∧
      X' ≡ᵐ[productP S] freeze T X :=
  (freeze_adapted hT hx).stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_continuous
    (freeze_cont hT hx)

end LSV.Identification
