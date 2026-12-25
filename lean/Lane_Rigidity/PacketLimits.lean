/-
For every denominator and level cutoff, choose the three tests
in the order b, k, c. The norm of k is known before c is selected.
-/
module

public import Lane_Rigidity.ApproxPacket

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology BoundedContinuousFunction unitInterval

namespace LSV.RateApprox
open RateControl Young BernsteinGrid RigidityGrid

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  {Q : Measure Z} [IsFiniteMeasure Q] {δ K e : ℝ}

def Packet.priceError (T : Packet Z δ K) (R : Reference) : ℝ :=
  ∫ x, |active R x - testValue T.k x.1 x.2| ∂R.law

def Packet.denomError (T : Packet Z δ K) (R : Reference) (g : ST → ℝ) : ℝ :=
  ∫ x, |clippedInv δ (g x) - T.b x| ∂refFlux R

def Packet.factorError (T : Packet Z δ K) (S : Steps Q) : ℝ :=
  ∫ p, |min (S.v p.1 p.2) K - T.c p| ∂Q.prod dt₁

def Packet.bound (T : Packet Z δ K) (R : Reference) (S : Steps Q) (g : ST → ℝ) : ℝ :=
  budget δ K ‖T.k‖ (T.denomError R g) (T.priceError R) (T.factorError S)

theorem choose_packet (R : Reference) (S : Steps Q) {g : ST → ℝ}
    (hg : Measurable g) (hδ : 0 < δ) (hK : 0 < K) (he : 0 < e) :
    ∃ T : Packet Z δ K, T.bound R S g ≤ e := by
  obtain ⟨b,hb,hbe⟩ := exists_denom_test R hg hδ (e := e/3/K) (by positivity)
  obtain ⟨k,hk,hke⟩ := exists_rate_test R (e := e/3/(K/δ)) (by positivity)
  obtain ⟨c,hc,hce⟩ := exists_factor_test S hK (e := e/3/(1+‖k‖/δ)) (by positivity)
  let T : Packet Z δ K := ⟨k,b,c,hk,hb,hc⟩
  have hu : K * T.denomError R g ≤ e/3 := (le_div_iff₀' hK).mp hbe
  have hv : (K/δ) * T.priceError R ≤ e/3 := (le_div_iff₀' (div_pos hK hδ)).mp hke
  have hw : (1+‖k‖/δ) * T.factorError S ≤ e/3 :=
    (le_div_iff₀' (by positivity : 0 < 1+‖k‖/δ)).mp hce
  have hn : 0 ≤ T.factorError S := integral_nonneg fun _ => abs_nonneg _
  refine ⟨T,?_⟩
  change K * T.denomError R g + (K/δ) * T.priceError R + (‖k‖/δ) * T.factorError S ≤ e
  linarith

omit [MeasurableSpace Z] [BorelSpace Z] in
theorem Packet.price_convergence (T : Packet Z δ K) (R : Reference)
    {n : ℕ → ℕ} (hN : ∀ j, 0 < n j) (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => ∫ z, R.loss T.k (n j) z ∂R.law) atTop (𝓝 (T.priceError R)) := by
  have hb : (∫ z, |z.2 * R.w z - testValue T.k z.1 z.2| ∂R.law) = T.priceError R := by
    apply integral_congr_ae
    filter_upwards [active_eq R] with z hz
    simp only [hz]
  rw [← hb]
  exact R.loss_limit T.k hN hn

theorem Packet.factor_pull (T : Packet Z δ K) (S : Steps Q) (hK : 0 < K)
    {E : Type*} [MeasurableSpace E] {P : Measure E} [SFinite P] {B : E → Z}
    (hb : MeasurePreserving B P Q) :
    (∫ p, |min (factorAt S B p) K - T.c (B p.1,p.2)| ∂P.prod dt₁) = T.factorError S := by
  have hi : Integrable (fun x => |min (S.v x.1 x.2) K - T.c x|) (Q.prod dt₁) :=
    ((trunc_factor_int S hK).sub (T.c.integrable (μ := Q.prod dt₁))).abs
  exact pull_integral (hb.prod (MeasurePreserving.id dt₁)) hi

def truncGap (S : Steps Q) (K : ℝ) (j : ℕ) :=
  ∫ p, |min (S.step j p.1 p.2) K - min (S.v p.1 p.2) K| ∂Q.prod dt₁

theorem Packet.factor_upper (T : Packet Z δ K) (S : Steps Q) (j : ℕ) (hK : 0 < K)
    {E : Type*} [MeasurableSpace E] {P : Measure E} [SFinite P] {B : E → Z}
    (hb : MeasurePreserving B P Q) :
    (∫ p, |min (stepAt S j B p) K - T.c (B p.1,p.2)| ∂P.prod dt₁) ≤
      truncGap S K j + T.factorError S := by
  have hi : Integrable (fun x => min (S.step j x.1 x.2) K) (Q.prod dt₁) :=
    (S.step_int j).inf (integrable_const _)
  have hj := T.c.integrable (μ := Q.prod dt₁)
  exact (pull_integral (hb.prod (MeasurePreserving.id dt₁)) (hi.sub hj).abs).le.trans
    (triangle_int hi (trunc_factor_int S hK) hj)

omit [MeasurableSpace Z] [BorelSpace Z] in
theorem Packet.price_pull (T : Packet Z δ K) {R : Reference} {E : Type*}
    [MeasurableSpace E] {P : Measure E} {U : E × ℝ → ℝ}
    (hU : Measurable U) (hP : (P.prod dt₁).map (fun w => (w.2,U w)) = R.law) :
    (∫ w, |atState U (active R) w - testValue T.k w.2 (U w)| ∂P.prod dt₁) = T.priceError R := by
  unfold Packet.priceError
  rw [← hP]
  exact (integral_map (measurable_snd.prodMk hU).aemeasurable
    (absdiff_meas (active_meas R) (test_cont T.k).measurable).aestronglyMeasurable).symm

end LSV.RateApprox
