/-
Section 4, the L² argument in squared form. If a = M b and a' = M b'
with M positive and possibly unbounded, C=√M b and C'=√M b'
satisfy C²=ab, C'²=a'b'. No integrability of M or 1/M is used.
-/
module

public import Lane_Rigidity.DiracRow

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Band

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

structure UnitFn (f : Ω → ℝ) : Prop where
  meas : Measurable f
  bounds : ∀ w, 0 ≤ f w ∧ f w ≤ 1

variable {a b c d M : Ω → ℝ}

theorem UnitFn.nn (h : UnitFn a) (w : Ω) : 0 ≤ a w := (h.bounds w).1
theorem UnitFn.le (h : UnitFn a) (w : Ω) : a w ≤ 1 := (h.bounds w).2
theorem UnitFn.integrable (h : UnitFn a) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable a μ :=
  Rigidity.bounded_integrable μ h.meas (fun x => Rigidity.unit_abs (h.bounds x))

theorem UnitFn.mul (ha : UnitFn a) (hb : UnitFn b) :
    UnitFn (fun w => a w * b w) :=
  ⟨ha.meas.mul hb.meas,fun w =>
    ⟨mul_nonneg (ha.nn w) (hb.nn w),(mul_le_of_le_one_left (hb.nn w) (ha.le w)).trans (hb.le w)⟩⟩

theorem UnitFn.indicator (ha : UnitFn a) {s : Set Ω} (hs : MeasurableSet s) :
    UnitFn (s.indicator a) := by
  refine ⟨ha.meas.indicator hs,?_⟩
  intro w
  by_cases hw : w ∈ s
  · rw [indicator_of_mem hw]
    exact ha.bounds w
  · rw [indicator_of_notMem hw]
    exact ⟨le_rfl,zero_le_one⟩

theorem UnitFn.expect (ha : UnitFn a) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    0 ≤ ∫ w, a w ∂μ ∧ (∫ w, a w ∂μ) ≤ 1 := by
  refine ⟨integral_nonneg ha.nn,?_⟩
  have h := integral_mono (ha.integrable μ) (integrable_const (1:ℝ)) ha.le
  simpa using h

def box (μ : Measure Ω) (a b : Ω → ℝ) := ∫ w, a w * b w ∂μ

omit [IsFiniteMeasure μ] in
theorem box_nonneg (ha : UnitFn a) (hb : UnitFn b) : 0 ≤ box μ a b :=
  integral_nonneg (ha.mul hb).nn

theorem box_pair_add (ha : UnitFn a) (hb : UnitFn b) (hc : UnitFn c) (hd : UnitFn d) :
    box μ (a+c) (b+d) = box μ a b + (box μ a d + box μ c b) + box μ c d := by
  unfold box
  erw [← integral_add (ha.mul hd |>.integrable μ) (hc.mul hb |>.integrable μ),
    ← integral_add (ha.mul hb |>.integrable μ)
      ((ha.mul hd |>.integrable μ).add (hc.mul hb |>.integrable μ)),
    ← integral_add ((ha.mul hb |>.integrable μ).add
      ((ha.mul hd |>.integrable μ).add (hc.mul hb |>.integrable μ))) (hc.mul hd |>.integrable μ)]
  apply integral_congr_ae
  exact Eventually.of_forall fun w => by simp only [Pi.add_apply]; ring

/-- Algebraic version of the L² Cauchy inequality. Unbounded row means
only occur in a pointwise proof of nonnegativity. -/
theorem box_discriminant (ha : UnitFn a) (hb : UnitFn b) (hc : UnitFn c) (hd : UnitFn d)
    (h : ∀ᵐ w ∂μ, 0 < M w ∧ a w = M w * b w ∧ c w = M w * d w) :
    (box μ a d + box μ c b)^2 ≤ 4 * box μ a b * box μ c d := by
  have hquad (t : ℝ) :
      0 ≤ box μ a b * (t*t) + (box μ a d + box μ c b)*t + box μ c d := by
    unfold box
    rw [← integral_mul_const,← integral_add (ha.mul hd |>.integrable μ)
      (hc.mul hb |>.integrable μ),← integral_mul_const]
    have i := (ha.mul hb |>.integrable μ).mul_const (t*t)
    have j := ((ha.mul hd |>.integrable μ).add (hc.mul hb |>.integrable μ)).mul_const t
    erw [← integral_add i j,← integral_add (i.add j) (hc.mul hd |>.integrable μ)]
    apply integral_nonneg_of_ae
    filter_upwards [h] with w hw
    change 0 ≤ a w*b w*(t*t) + (a w*d w+c w*b w)*t+c w*d w
    rw [hw.2.1, hw.2.2]
    convert mul_nonneg hw.1.le (sq_nonneg (b w*t + d w)) using 1
    ring
  have hq := discrim_le_zero hquad
  unfold discrim at hq
  nlinarith only [hq]

/-- Combining two disjoint bands. The final square is the
Cauchy--Schwarz inequality in the two deterministic coordinates. -/
theorem box_merge (ha : UnitFn a) (hb : UnitFn b) (hc : UnitFn c) (hd : UnitFn d)
    (h : ∀ᵐ w ∂μ, 0 < M w ∧ a w = M w * b w ∧ c w = M w * d w)
    {x y u v k : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hl : box μ a b ≤ k*x*y) (hr : box μ c d ≤ k*u*v) :
    box μ (a+c) (b+d) ≤ k*(x+u)*(y+v) := by
  have hp := mul_le_mul hl hr (box_nonneg hc hd) (mul_nonneg (mul_nonneg hk hx) hy)
  have hs : box μ a d + box μ c b ≤ k*(x*v+u*y) := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (box_discriminant ha hb hc hd h).trans ?_
    nlinarith only [hp,sq_nonneg (k*(x*v-u*y))]
  rw [box_pair_add ha hb hc hd]
  linarith only [hl,hr,hs]

/-- Equality from the complement. This is the equality case of the
triangle and Cauchy inequalities without dividing by the mass of A or
its complement. It also covers p=0 and p=1. -/
theorem box_equality (ha : UnitFn a) (hb : UnitFn b) (hc : UnitFn c) (hd : UnitFn d)
    (h : ∀ᵐ w ∂μ, 0 < M w ∧ a w = M w * b w ∧ c w = M w * d w)
    {x y X Y p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : x = p * X)
    (hA : box μ a b ≤ x*y)
    (hAc : box μ (c-a) (d-b) ≤ (X-x)*(Y-y))
    (hall : X*Y ≤ box μ c d) :
    ∀ᵐ w ∂μ, a w = p*c w ∧ b w = p*d w := by
  let f := fun w => (a w-p*c w)*(b w-p*d w)
  have hnn : 0 ≤ᵐ[μ] f := by
    filter_upwards [h] with w hw
    change 0 ≤ (a w-p*c w)*(b w-p*d w)
    rw [hw.2.1,hw.2.2,show M w * b w - p*(M w*d w) = M w*(b w-p*d w) by ring]
    rw [mul_assoc,← sq]
    exact mul_nonneg hw.1.le (sq_nonneg _)
  have i := (ha.mul hb).integrable μ
  have j := ((hc.integrable μ).sub (ha.integrable μ)).mul_bdd
    (hd.meas.sub hb.meas).aestronglyMeasurable
    (Eventually.of_forall (fun w => show ‖d w - b w‖ ≤ 1 from by
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith [hb.nn w,hb.le w,hd.nn w,hd.le w]))
  have k := (hc.mul hd).integrable μ
  have hf : f = (fun w => (1-p)*(a w*b w) + p*((c w-a w)*(d w-b w)) -
      (p*(1-p))*(c w*d w)) := by funext w; unfold f; ring
  have hi : Integrable f μ := by
    rw [hf]
    exact ((i.const_mul _).add (j.const_mul _)).sub (k.const_mul _)
  have hle : (∫ w, f w ∂μ) ≤ 0 := by
    rw [hf]
    erw [integral_sub ((i.const_mul (1-p)).add (j.const_mul p)) (k.const_mul _),
      integral_add (i.const_mul _) (j.const_mul _),integral_const_mul,
      integral_const_mul,integral_const_mul]
    change (1-p)*box μ a b + p*box μ (c-a) (d-b) - (p*(1-p))*box μ c d ≤ 0
    have h1 := sub_nonneg.mpr hp'
    refine (sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left hA h1)
      (mul_le_mul_of_nonneg_left hAc hp)) (mul_le_mul_of_nonneg_left hall (mul_nonneg hp h1))).trans ?_
    rw [hx]
    exact le_of_eq (by ring)
  have he := (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp
    (le_antisymm hle (integral_nonneg_of_ae hnn))
  filter_upwards [h,he] with w hw hw'
  change (a w-p*c w)*(b w-p*d w) = 0 at hw'
  rw [hw.2.1,hw.2.2,show M w * b w - p*(M w*d w) = M w*(b w-p*d w) by ring,
    mul_assoc,← sq] at hw'
  have hz := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hw').resolve_left hw.1.ne'))
  exact ⟨by rw [hw.2.1,hw.2.2,hz]; ring,hz⟩

end LSV.Band
