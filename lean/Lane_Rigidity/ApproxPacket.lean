/-
§8. The common continuous rate ℓ(t,u,z)=k(t,u)b_c(t,u)c_K(z,t).
The rate test is extended by projection as in §7, so no norm
outside the compact square can enter the error estimate.
-/
module

public import Lane_Rigidity.ApproxInputs

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology BoundedContinuousFunction unitInterval

namespace LSV.RateApprox
open RateControl Young BernsteinGrid RigidityGrid

structure Packet (Z : Type*) [TopologicalSpace Z] (δ K : ℝ) where
  k : Test
  b : ST →ᵇ ℝ
  c : (Z × ℝ) →ᵇ ℝ
  hk : ∀ t u, 0 ≤ testValue k t u
  hb : ∀ x, 0 ≤ b x ∧ b x ≤ 1 / δ
  hc : ∀ x, 0 ≤ c x ∧ c x ≤ K

variable {Z : Type*} [TopologicalSpace Z] {δ K : ℝ}

theorem Packet.rate_bounds (T : Packet Z δ K) (t u : ℝ) :
    0 ≤ testValue T.k t u ∧ testValue T.k t u ≤ ‖T.k‖ :=
  ⟨T.hk t u, (le_abs_self _).trans (test_bound _ t u)⟩

def Packet.val (T : Packet Z δ K) (x : ℝ × ℝ × Z) : ℝ :=
  testValue T.k x.1 x.2.1 * T.b (x.1,x.2.1) * T.c (x.2.2,x.1)

theorem Packet.range (T : Packet Z δ K) (x : ℝ × ℝ × Z) :
    0 ≤ T.val x ∧ T.val x ≤ ‖T.k‖ * (1/δ) * K := by
  have h := T.rate_bounds x.1 x.2.1
  have hb := T.hb (x.1,x.2.1)
  have hc := T.hc (x.2.2,x.1)
  have h₀ := mul_nonneg (norm_nonneg T.k) (hb.1.trans hb.2)
  exact ⟨mul_nonneg (mul_nonneg h.1 hb.1) hc.1,
    mul_le_mul (mul_le_mul h.2 hb.2 hb.1 (norm_nonneg _)) hc.2 hc.1 h₀⟩

def Packet.test (T : Packet Z δ K) : (ℝ × ℝ × Z) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨T.val,
    (((test_cont T.k).comp (continuous_fst.prodMk continuous_snd.fst)).mul
      (T.b.continuous.comp (continuous_fst.prodMk continuous_snd.fst))).mul
      (T.c.continuous.comp (continuous_snd.snd.prodMk continuous_fst))⟩
    (‖T.k‖ * (1 / δ) * K)
    (fun x y => (Real.dist_eq _ _).le.trans (abs_sub_le_window (T.range x) (T.range y)))

theorem Packet.nonneg (T : Packet Z δ K) (x : ℝ × ℝ × Z) : 0 ≤ T.test x := (T.range x).1

def readAt {E : Type*} (ℓ : (ℝ × ℝ × Z) →ᵇ ℝ) (U : E × ℝ → ℝ)
    (B : E → Z) (p : E × ℝ) : ℝ := ℓ (p.2,U p,B p.1)

def lossAt {E : Type*} [MeasurableSpace E] (P : Measure E)
    (d : E × ℝ → ℝ) (U : E × ℝ → ℝ) (B : E → Z) (ℓ : (ℝ × ℝ × Z) →ᵇ ℝ) : ℝ :=
  ∫ w, |d w - readAt ℓ U B w| ∂P.prod dt₁

def cutLoss {E : Type*} [MeasurableSpace E] (P : Measure E)
    (v A m U : E × ℝ → ℝ) (B : E → Z) (T : Packet Z δ K) : ℝ :=
  lossAt P (fun w => cut δ K (A w) (m w) (v w)) U B T.test

variable [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  {E : Type*} [MeasurableSpace E] {P : Measure E} [IsFiniteMeasure P]
  {B : E → Z} {U v d A m : E × ℝ → ℝ}

theorem readAt_meas (ℓ : (ℝ × ℝ × Z) →ᵇ ℝ) (hU : Measurable U) (hB : Measurable B) :
    Measurable (readAt ℓ U B) :=
  ℓ.continuous.measurable.comp (measurable_snd.prodMk (hU.prodMk (hB.comp measurable_fst)))

theorem readAt_int (ℓ : (ℝ × ℝ × Z) →ᵇ ℝ) (hU : Measurable U) (hB : Measurable B) :
    Integrable (readAt ℓ U B) (P.prod dt₁) :=
  (integrable_const ‖ℓ‖).mono' (readAt_meas ℓ hU hB).aestronglyMeasurable
    (Eventually.of_forall fun _ => ℓ.norm_coe_le_norm _)

theorem lossAt_bound (T : Packet Z δ K) (hδ : 0 < δ) (hK : 0 < K)
    (h : Law (P.prod dt₁) v d A m) (hU : Measurable U) (hB : Measurable B) :
    lossAt P d U B T.test ≤ cutError (P.prod dt₁) v d A m δ K + cutLoss P v A m U B T :=
  triangle_int h.idrift (h.cut_int hδ hK) (readAt_int T.test hU hB)

omit [SecondCountableTopology Z] in
theorem cutLoss_bound (T : Packet Z δ K) (hδ : 0 < δ) (hK : 0 < K)
    (h : Law (P.prod dt₁) v d A m) (hi : Integrable A (P.prod dt₁))
    (hU : Measurable U) (hB : Measurable B) :
    cutLoss P v A m U B T ≤ budget δ K ‖T.k‖
      (∫ w, A w * |clippedInv δ (m w) - T.b (w.2,U w)| ∂P.prod dt₁)
      (∫ w, |A w - testValue T.k w.2 (U w)| ∂P.prod dt₁)
      (∫ w, |min (v w) K - T.c (B w.1,w.2)| ∂P.prod dt₁) := by
  exact h.budget hi hδ hK
    ((test_cont T.k).measurable.comp (measurable_snd.prodMk hU)) (fun _ => T.rate_bounds _ _)
    (T.b.continuous.measurable.comp (measurable_snd.prodMk hU)) (fun _ => T.hb _)
    (T.c.continuous.measurable.comp ((hB.comp measurable_fst).prodMk measurable_snd))
      (fun _ => T.hc _)

end LSV.RateApprox
