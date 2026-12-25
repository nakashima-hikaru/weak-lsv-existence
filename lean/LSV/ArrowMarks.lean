module

public import LSV.ArrowCross
public import LSV.ArrowPaths
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-! # Finite time-dependent marked intensities.
The rate may be unbounded in time. Every mark has its own deterministic
offered clock. Only the current state determines which proposals are used. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace LSV.Arrows

structure Marks (M : Type) where
  s : ℝ
  b : ℝ
  density : M → ℝ → ℝ
  nn : ∀ i t, 0 ≤ density i t
  meas : ∀ i, Measurable (density i)
  int : ∀ i, Integrable (density i)

namespace Marks
variable {M : Type} [MeasurableSpace M] [Fintype M] (d : Marks M)

def spread (i : M) : Measure ℝ :=
  (volume.restrict (Ioc d.s d.b)).withDensity (fun t ↦ ENNReal.ofReal (d.density i t))

def offer (i : M) : Measure (ℝ × M) := (d.spread i).map fun t ↦ (t,i)
def clock := ∑ i : M, d.offer i

instance spread_finite (i : M) : IsFiniteMeasure (d.spread i) :=
  isFiniteMeasure_withDensity_ofReal (d.int i).integrableOn.hasFiniteIntegral

instance offer_finite (i : M) : IsFiniteMeasure (d.offer i) := by
  unfold offer
  infer_instance

instance clock_finite : IsFiniteMeasure d.clock := by
  unfold clock
  infer_instance

theorem time_ae {p : ℝ → Prop} (hp : MeasurableSet {t | p t})
    (ha : ∀ᵐ t ∂volume.restrict (Ioc d.s d.b), p t) :
    ∀ᵐ e ∂d.clock, p e.1 := by
  rw [ae_iff,clock,sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have h : ∀ᵐ t ∂d.spread i, p t :=
    ae_iff.mpr ((withDensity_absolutelyContinuous _ _) (ae_iff.mp ha))
  have hi : ∀ᵐ e ∂d.offer i, p e.1 := by
    exact (ae_map_iff (measurable_id.prodMk (measurable_const (a:=i))).aemeasurable
      (hp.preimage measurable_fst)).mpr h
  exact ae_iff.mp hi

theorem nonatomic (t : ℝ) : ∀ᵐ e ∂d.clock, e.1 ≠ t := by
  apply d.time_ae (measurableSet_singleton t).compl
  apply ae_restrict_of_ae
  simp [ae_iff]

theorem inside : ∀ᵐ e ∂d.clock, e.1 ∈ Ioc d.s d.b :=
  d.time_ae measurableSet_Ioc (ae_restrict_mem measurableSet_Ioc)

def push (F : ℝ × M → ℝ) (t : ℝ) := ∑ i, d.density i t * F (t,i)

theorem integrable_push {F : ℝ × M → ℝ}
    (hF : Measurable F) {c : ℝ} (hc : ∀ e, |F e| ≤ c) : Integrable (d.push F) :=
  integrable_finsetSum _ fun i _ ↦ (d.int i).mul_bdd
    (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (ae_of_all _ (fun _ ↦ by rw [Real.norm_eq_abs]; exact hc _))

theorem integral_clock {F : ℝ × M → ℝ}
    (hF : Measurable F) {c : ℝ} (hc : ∀ e, |F e| ≤ c) :
    ∫ e, F e ∂d.clock = ∫ u in Ioc d.s d.b, d.push F u := by
  have hi (i : M) : Integrable F (d.offer i) :=
    (integrable_const c).mono' hF.aestronglyMeasurable
      (ae_of_all _ fun e ↦ by rw [Real.norm_eq_abs];exact hc e)
  have ht (i : M) : Integrable (fun u ↦ d.density i u * F (u,i)) :=
    (d.int i).mul_bdd
      (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ (fun _ ↦ by rw [Real.norm_eq_abs]; exact hc _))
  unfold clock push
  rw [integral_finsetSum_measure (μ:=d.offer) (fun i _ ↦ hi i),
    integral_finsetSum _ (fun i _ ↦ (ht i).integrableOn)]
  apply Finset.sum_congr rfl
  intro i _
  unfold offer spread
  rw [integral_map (measurable_id'.prodMk (measurable_const (a:=i))).aemeasurable
    hF.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul₀
      (d.meas i).ennreal_ofReal.aemeasurable (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (d.nn _ _)]

theorem integral_until {F : ℝ × M → ℝ}
    (hF : Measurable F) {c : ℝ} (hc : ∀ e, |F e| ≤ c) {t : ℝ} (ht : t ≤ d.b) :
    (∫ e, if e.1 ≤ t then F e else 0 ∂d.clock) = ∫ u in Ioc d.s t, d.push F u := by
  let H (e : ℝ × M) := if e.1 ≤ t then F e else 0
  have hm : Measurable H := Measurable.ite
    (measurableSet_le measurable_fst measurable_const) hF measurable_const
  have hb : ∀ e, |H e| ≤ |c| := by
    intro e
    unfold H
    split
    · exact (hc _).trans (le_abs_self _)
    · simp
  have eq : d.push H = (Iic t).indicator (d.push F) := by
    funext u
    by_cases hu : u ≤ t <;> simp [push,H,hu]
  change (∫ e, H e ∂d.clock) = _
  rw [d.integral_clock hm hb, eq,integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioc_inter_Iic,inf_eq_right.mpr ht]

end Marks
end LSV.Arrows
