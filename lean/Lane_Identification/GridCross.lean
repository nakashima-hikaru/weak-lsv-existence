module

public import Lane_Identification.SquareTest
public import LSV.GridDynamics

@[expose] public section

/-!
# §8. Replacement of the Brownian segment by its terminal coupling

This is a single interval estimate on the actual finite-grid probability
space. Only moments conditional on the start sigma-field are used. The
Brownian path between two consecutive mesh points need not be Brownian in
the enlarged prelimit filtration.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open scoped ENNReal BoundedContinuousFunction

namespace LSV.Identification

variable {Ω : Type*} {F : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω}
  {X Y Z ξ : Ω → ℝ} {C δ κ s t : ℝ}

lemma bounded_predictable_mul (hX : AEStronglyMeasurable X P)
    (hb : ∀ᵐ ω ∂P, |X ω| ≤ C) (hY : MemLp Y 2 P) :
    MemLp (fun ω => X ω * Y ω) 2 P := by
  apply (hY.const_mul C).mono (hX.mul hY.aestronglyMeasurable)
  filter_upwards [hb] with ω hω
  rw [Pi.mul_apply,norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hω.trans (le_abs_self C)) (abs_nonneg _)

lemma expand_square (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    (∫ ω, (X ω - Y ω)^2 ∂P) = (∫ ω, X ω^2 ∂P) + (∫ ω, Y ω^2 ∂P) -
      2 * ∫ ω, X ω * Y ω ∂P := by
  have he : (fun ω => (X ω - Y ω)^2) = fun ω => X ω^2 + Y ω^2 - 2*(X ω*Y ω) := by
    ext; ring
  erw [he,integral_sub (hX.integrable_sq.add hY.integrable_sq) ((hX.integrable_mul hY).const_mul 2),
    integral_add hX.integrable_sq hY.integrable_sq, integral_const_mul]
  rfl

variable [IsProbabilityMeasure P]

lemma segment_weight (hle : F ≤ m) (hZ : Measurable[F] Z)
    (hb : ∀ᵐ ω ∂P, |Z ω| ≤ C) (hx : Integrable X P)
    (hy : Integrable Y P) (he : P[X | F] =ᵐ[P] P[Y | F]) :
    (∫ ω, Z ω * X ω ∂P) = ∫ ω, Z ω * Y ω ∂P := by
  have h : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ C := by simpa [Real.norm_eq_abs] using hb
  have hz := (hZ.mono hle le_rfl).aestronglyMeasurable (μ := P)
  have h1 := condExp_mul_of_stronglyMeasurable_left hZ.stronglyMeasurable
    (show Integrable (Z * X) P from hx.bdd_mul hz h) hx
  have h2 := condExp_mul_of_stronglyMeasurable_left hZ.stronglyMeasurable
    (show Integrable (Z * Y) P from hy.bdd_mul hz h) hy
  change (∫ ω, (Z * X) ω ∂P) = ∫ ω, (Z * Y) ω ∂P
  rw [← integral_condExp hle, integral_congr_ae h1, ← integral_condExp hle (f := Z * Y),
    integral_congr_ae h2]
  apply integral_congr_ae
  filter_upwards [he] with ω hω
  exact congrArg (Z ω * ·) hω

lemma square_weight (hle : F ≤ m) (hZ : Measurable[F] Z)
    (hb : ∀ᵐ ω ∂P, |Z ω| ≤ C)
    (hy : MemLp Y 2 P) (he : P[fun ω => Y ω^2 | F] =ᵐ[P] fun _ => t - s) :
    (∫ ω, (Z ω * Y ω)^2 ∂P) = (∫ ω, Z ω ^ 2 ∂P) * (t-s) := by
  have h : ∀ᵐ ω ∂P, |Z ω^2| ≤ C^2 := by
    filter_upwards [hb] with ω hω
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hω _
  have he' : P[fun ω => Y ω^2 | F] =ᵐ[P] P[fun _ => t - s | F] := by
    rwa [condExp_const hle]
  simp_rw [mul_pow]
  rw [segment_weight hle (hZ.pow_const 2) h hy.integrable_sq (integrable_const (t-s)) he',
    integral_mul_const]

omit [IsProbabilityMeasure P] in
lemma replaced_cross (hδ : 0 < δ) (hC : 0 ≤ C)
    (hZ : Measurable Z) (hb : ∀ᵐ ω ∂P, |Z ω| ≤ C)
    (hx : MemLp X 2 P) (hy : MemLp Y 2 P) (hξ : MemLp ξ 2 P)
    (hc : (∫ ω, (Y ω - ξ ω)^2 ∂P) ≤ (t-s)*δ^2) :
    2 * |(∫ ω, X ω * (Z ω * Y ω) ∂P) - ∫ ω, Z ω * (X ω * ξ ω) ∂P| ≤
        C * δ * ((∫ ω, X ω^2 ∂P) + (t-s)) := by
  have hy' := bounded_predictable_mul hZ.aestronglyMeasurable hb hy
  have hi : Integrable (fun ω => Z ω * (X ω * ξ ω)) P :=
    (hx.integrable_mul hξ).bdd_mul hZ.aestronglyMeasurable
      (c := C) (by simpa [Real.norm_eq_abs] using hb)
  have hj : Integrable (fun ω => X ω * (Z ω * Y ω)) P := hx.integrable_mul hy'
  have hd : Integrable (fun ω => (Y ω - ξ ω)^2) P := (hy.sub hξ).integrable_sq
  rw [← integral_sub hj hi]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [← integral_const_mul]
  apply le_trans (b := ∫ ω, C * (δ * X ω^2 + (Y ω - ξ ω)^2 * δ⁻¹) ∂P)
  · refine integral_mono_ae ((hj.sub hi).abs.const_mul 2)
      (((hx.integrable_sq.const_mul δ).add (hd.mul_const δ⁻¹)).const_mul C) ?_
    filter_upwards [hb] with ω hω
    change 2 * |X ω * (Z ω * Y ω) - Z ω * (X ω * ξ ω)| ≤ _
    rw [show X ω * (Z ω * Y ω) - Z ω * (X ω * ξ ω) =
      Z ω * (X ω * (Y ω - ξ ω)) by ring,abs_mul,abs_mul,
      show 2 * (|Z ω| * (|X ω| * |Y ω - ξ ω|)) = |Z ω| * (2 * |X ω| * |Y ω - ξ ω|) by ring]
    apply mul_le_mul hω _ (by positivity) hC
    rw [← mul_le_mul_iff_right₀ hδ]
    field_simp
    nlinarith [sq_nonneg (δ * |X ω| - |Y ω - ξ ω|), sq_abs (X ω), sq_abs (Y ω - ξ ω)]
  · rw [integral_const_mul,integral_add (hx.integrable_sq.const_mul δ) (hd.mul_const δ⁻¹),
      integral_const_mul, integral_mul_const]
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr hδ.le))) hC)
    exact le_of_eq (by field_simp)

abbrev segmentLaw (P : Measure Ω) (s t : ℝ) :=
  P.prod (volume.restrict (Ioc s t))

def activeRoot (κ a : ℝ) : ℝ := if κ ≤ a then √a else 0

lemma real_segment (P : Measure Ω) [IsProbabilityMeasure P] (hst : s ≤ t) :
    (segmentLaw P s t).real Set.univ = t - s := by
  have h := integral_prod (fun _ : Ω × ℝ => (1:ℝ))
    (integrable_const (μ := segmentLaw P s t) (1:ℝ))
  simp only [integral_const,smul_eq_mul,mul_one,probReal_univ,one_mul] at h
  refine h.trans ?_
  rw [Measure.real_def,Measure.restrict_apply_univ, ← Measure.real_def,
    Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hst)]

variable {a : Ω × ℝ → ℝ}

omit [IsProbabilityMeasure P] in
lemma mem_root (ha : Integrable a (segmentLaw P s t))
    (hn : ∀ᵐ p ∂segmentLaw P s t, 0 ≤ a p) :
    MemLp (fun p => √(a p)) 2 (segmentLaw P s t) := by
  have h := ha.aestronglyMeasurable.aemeasurable.sqrt
  rw [memLp_two_iff_integrable_sq h.aestronglyMeasurable]
  exact ha.congr <| hn.mono fun _ hp => (Real.sq_sqrt hp).symm

omit [IsProbabilityMeasure P] in
lemma active_root_mem (κ : ℝ) (ha : Integrable a (segmentLaw P s t))
    (hn : ∀ᵐ p ∂segmentLaw P s t, 0 ≤ a p) :
    MemLp (fun p => activeRoot κ (a p)) 2 (segmentLaw P s t) := by
  have hm : Measurable (activeRoot κ) :=
    Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_id'.sqrt measurable_const
  apply (mem_root ha hn).mono (hm.comp_aemeasurable ha.aemeasurable).aestronglyMeasurable
  exact Eventually.of_forall fun p => by
    change ‖activeRoot κ (a p)‖ ≤ ‖√(a p)‖
    unfold activeRoot
    split
    · exact le_rfl
    · simp

lemma active_lower (κ a : ℝ) : |activeRoot κ a - √a| ≤ √κ := by
  unfold activeRoot
  split
  · simp
  · simp only [zero_sub,abs_neg,abs_of_nonneg (Real.sqrt_nonneg a)]
    exact Real.sqrt_le_sqrt (not_le.mp (by assumption)).le

lemma segment_active (hle : F ≤ m) (hZ : Measurable[F] Z)
    (hb : ∀ᵐ ω ∂P, |Z ω| ≤ C) (hst : s ≤ t)
    (ha : Integrable a (segmentLaw P s t))
    (hn : ∀ᵐ p ∂segmentLaw P s t, 0 ≤ a p)
    (hx : MemLp X 2 P) (hξ : MemLp ξ 2 P)
    (he : P[X * ξ | F] =ᵐ[P] P[fun ω => ∫ r in Ioc s t, activeRoot κ (a (ω,r)) | F]) :
    |(∫ ω, Z ω * (X ω * ξ ω) ∂P) -
        ∫ p, Z p.1 * √(a p) ∂segmentLaw P s t| ≤ C * √κ * (t-s) := by
  have hi := (active_root_mem κ ha hn).integrable (by norm_num)
  have hb' : ∀ᵐ p ∂segmentLaw P s t, |Z p.1| ≤ C := Measure.quasiMeasurePreserving_fst.ae hb
  have hz : MemLp (fun p => Z p.1) 2 (segmentLaw P s t) :=
    MemLp.of_bound ((hZ.mono hle le_rfl).comp measurable_fst).aestronglyMeasurable C
      (by simpa only [Real.norm_eq_abs] using hb')
  have hj : Integrable (fun p => Z p.1 * activeRoot κ (a p)) (segmentLaw P s t) :=
    hz.integrable_mul (active_root_mem κ ha hn)
  have hk : Integrable (fun p => Z p.1 * √(a p)) (segmentLaw P s t) :=
    hz.integrable_mul (mem_root ha hn)
  have hh : (∫ ω, Z ω * (X ω * ξ ω) ∂P) =
      ∫ p, Z p.1 * activeRoot κ (a p) ∂segmentLaw P s t := by
    rw [integral_prod _ hj]
    simp_rw [integral_const_mul]
    exact segment_weight hle hZ hb (hx.integrable_mul hξ) hi.integral_prod_left he
  rw [hh,← integral_sub hj hk]
  apply le_trans abs_integral_le_integral_abs
  have h0 : (∫ _p, C * √κ ∂segmentLaw P s t) = C * √κ * (t-s) := by
    rw [integral_const,real_segment _ hst,smul_eq_mul,mul_comm]
  rw [← h0]
  apply integral_mono_ae (hj.sub hk).abs (integrable_const _)
  filter_upwards [hb'] with p hp
  change |Z p.1 * activeRoot κ (a p) - Z p.1 * √(a p)| ≤ C * √κ
  rw [← mul_sub,abs_mul]
  exact mul_le_mul hp (active_lower κ _) (abs_nonneg _) ((abs_nonneg _).trans hp)

/-- The fine-cell diagonal estimate, with Young's parameter δ chosen so
that the coupling residual is at most (t-s)δ². -/
theorem segment_square (hle : F ≤ m) (hZ : Measurable[F] Z)
    (hC : 0 ≤ C) (hb : ∀ᵐ ω ∂P, |Z ω| ≤ C) (hst : s ≤ t)
    (ha : Integrable a (segmentLaw P s t))
    (hn : ∀ᵐ p ∂segmentLaw P s t, 0 ≤ a p)
    (hx : MemLp X 2 P) (hy : MemLp Y 2 P) (hξ : MemLp ξ 2 P)
    (hx₂ : (∫ ω, (X ω)^2 ∂P) = ∫ p, a p ∂segmentLaw P s t)
    (hy₂ : P[fun ω => Y ω^2 | F] =ᵐ[P] fun _ => t - s)
    (he : P[X * ξ | F] =ᵐ[P] P[fun ω => ∫ r in Ioc s t, activeRoot κ (a (ω,r)) | F])
    (hδ : 0 < δ)
    (hc : (∫ ω, (Y ω - ξ ω)^2 ∂P) ≤ (t-s)*δ^2) :
    |(∫ ω, (X ω - Z ω*Y ω)^2 ∂P) -
      ∫ p, (√(a p) - Z p.1)^2 ∂segmentLaw P s t| ≤
      C * δ * ((∫ p, a p ∂segmentLaw P s t) + (t-s)) + 2*C*√κ*(t-s) := by
  have hz := hZ.mono hle le_rfl
  have hy' := bounded_predictable_mul hz.aestronglyMeasurable hb hy
  have hb' : ∀ᵐ p ∂segmentLaw P s t, |Z p.1| ≤ C := Measure.quasiMeasurePreserving_fst.ae hb
  have hz' : MemLp (fun p => Z p.1) 2 (segmentLaw P s t) :=
    MemLp.of_bound (hz.comp measurable_fst).aestronglyMeasurable C
      (by simpa only [Real.norm_eq_abs] using hb')
  have hr : (∫ p, (√(a p))^2 ∂segmentLaw P s t) = ∫ p, a p ∂segmentLaw P s t :=
    integral_congr_ae <| hn.mono fun _ hp => Real.sq_sqrt hp
  have hk : (∫ p, (Z p.1)^2 ∂segmentLaw P s t) = (∫ ω, (Z ω)^2 ∂P) * (t-s) := by
    rw [integral_prod _ hz'.integrable_sq]
    simp_rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hst),smul_eq_mul]
    rw [integral_const_mul, mul_comm]
  have hi := replaced_cross hδ hC hz hb hx hy hξ hc
  have hj := segment_active hle hZ hb hst ha hn hx hξ he
  rw [hx₂] at hi
  rw [expand_square hx hy',expand_square (mem_root ha hn) hz',hr,hk,
    hx₂,square_weight hle hZ hb hy hy₂]
  simp_rw [mul_comm (√(a _)) (Z _)]
  rw [abs_le]
  have him := mul_le_mul_of_nonneg_left
    (neg_le_abs ((∫ ω, X ω * (Z ω*Y ω) ∂P) - ∫ ω, Z ω * (X ω*ξ ω) ∂P)) (by norm_num : (0:ℝ) ≤ 2)
  have hip := mul_le_mul_of_nonneg_left
    (le_abs_self ((∫ ω, X ω * (Z ω*Y ω) ∂P) - ∫ ω, Z ω * (X ω*ξ ω) ∂P)) (by norm_num : (0:ℝ) ≤ 2)
  obtain ⟨hjm,hjp⟩ := abs_le.mp hj
  constructor <;> linarith only [hi,him,hip,hjm,hjp]

end LSV.Identification
