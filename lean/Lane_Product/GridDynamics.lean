module

public import Lane_Product.GridIBP
public import Lane_Product.GridLimits

@[expose] public section

/-!
# §8. Both grid balances from only the linear primitive dynamics.

The hypotheses are the sectionwise AC equation for the unshifted
cumulative function, and the spatial cell mass identity. The quadratic
product identity and both integrated balances are conclusions.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace LSV.ProductMeasure
open Forward

variable {F H p G G' S Q r : Point → ℝ} {v : Point} {t s d a u : ℝ} {k j : ℝ → ℝ}

def velocity (d : ℝ) (F H p G' G : Point → ℝ) (x : Point) :=
  backDiff d (fun y => G' y * (F y * p y)) x + G x * (H x * p x)

def debit (Q F r p : Point → ℝ) (x : Point) := Q x * F x * (r x * p x)

theorem velocity_int (d : ℝ) (iF : Integrable F) (iH : Integrable H)
    (hp : UnitRow p) (hG' : UnitRow G') (hG : UnitRow G) :
    Integrable (velocity d F H p G' G) :=
  (backDiff_int d (hG'.mul_left (hp.mul_right iF))).add (hG.mul_left (hp.mul_right iH))

theorem debit_int (iQ : Integrable (fun x => Q x * F x)) (hr : UnitRow r) (hp : UnitRow p) :
    Integrable (debit Q F r p) :=
  (hr.mul hp).mul_right iQ

theorem velocity_pair (q : Probe u a k j) (d : ℝ) (iF : Integrable F) (iH : Integrable H)
    (hp : UnitRow p) (hG' : UnitRow G') (hG : UnitRow G) :
    stripTest t s (velocity d F H p G' G) k = gridRate t s F H p G' G k (dProbe k d) := by
  have hf := hG'.mul_left (hp.mul_right iF)
  unfold velocity gridRate
  rw [stripTest_add q (backDiff_int d hf) (hG.mul_left (hp.mul_right iH)),
    stripTest_ibp q hf,stripTest_pair,stripTest_pair]

theorem debit_pair :
    stripTest t s (debit Q F r p) k =
    gridPair t s (fun x => Q x * F x) (fun x => r x * p x) (fun _ => 1) k := by
  rw [gridPair_strip]
  exact integral_congr_ae (Eventually.of_forall fun _ => by simp only [debit]; ring)

/-- Cumulative equation from a discrete forward law. Besides the
elementary translation relation only the linear evolution is required. -/
structure Dynamics (Q F H r p S G : Point → ℝ) (d t s : ℝ) : Prop where
  ac : ∀ y, AbsolutelyContinuousOnInterval (fun r => S (r,y)) t s
  shift : ∀ x : Point, G x = S (x.1,x.2+d)
  step : ∀ᵐ b ∂volume.restrict (Ioc t s),
    ∀ y, G (b,y) - S (b,y) = d * (Q (b,y) * r (b,y))
  deriv : ∀ᵐ b ∂volume.restrict (Ioc t s), ∀ y,
    HasDerivAt (fun a => S (a,y))
      (velocity d F H p (fun _ => 1) (fun _ => 1) (b,y)) b

theorem Dynamics.square (h : Dynamics Q F H r p S G d t s) (hd : 0 < d) :
    ∀ᵐ b ∂volume.restrict (Ioc t s), ∀ y, HasDerivAt (fun a => S (a,y) ^ 2)
      (2 * (velocity d F H p G S (b,y) - debit Q F r p (b,y))) b := by
  filter_upwards [h.step,h.deriv] with b hb hder
  intro y
  have h₀ : G (b,y-d) = S (b,y) := by simp [h.shift]
  have h₁ : G (b,y) = d * (Q (b,y) * r (b,y)) + S (b,y) :=
    sub_eq_iff_eq_add.mp (hb y)
  have he : velocity d F H p G S (b,y) - debit Q F r p (b,y) =
      S (b,y) * velocity d F H p (fun _ => 1) (fun _ => 1) (b,y) := by
    simp only [velocity,backDiff,debit,h₀,h₁,one_mul]
    field_simp [hd.ne']
    ring
  rw [he]
  convert (hder y).pow 2 using 1
  push_cast
  ring

theorem Dynamics.balances (h : Dynamics Q F H r p S G d v.1 s) (ht : v.1 ≤ s) (hd : 0 < d)
    (hS : UnitRow S) (hG : UnitRow G) (hr : UnitRow r) (hp : UnitRow p)
    (iF : Integrable F) (iH : Integrable H) (iQ : Integrable (fun x => Q x * F x)) :
    Balance Q F H r p S G d v s a := by
  have h₁ : UnitRow (fun _ : Point => 1) := (const_one_slice v.1 s).row
  have h₂ : UnitRow (fun x => S x ^ 2) := by simpa only [sq] using hS.mul hS
  have ac₂ (y : ℝ) : AbsolutelyContinuousOnInterval (fun r => S (r,y) ^ 2) v.1 s := by
    simpa only [sq,Pi.mul_def] using (h.ac y).mul (h.ac y)
  intro k j hkj
  constructor
  · exact (stripTest_time hkj ht hS (velocity_int d iF iH hp h₁ h₁) h.ac h.deriv).symm.trans
      (velocity_pair hkj d iF iH hp h₁ h₁)
  · let A := velocity d F H p G S
    let D := debit Q F r p
    have ia : Integrable A := velocity_int d iF iH hp hG hS
    have idb : Integrable D := debit_int iQ hr hp
    have isq : Integrable (fun x => 2 * (A x - D x)) := (ia.sub idb).const_mul 2
    have hs := stripTest_time hkj ht h₂ isq ac₂ (h.square hd)
    have hm : stripTest v.1 s (fun x => 2 * (A x - D x)) k =
        2 * stripTest v.1 s (fun x => A x - D x) k := by
      unfold stripTest
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
    rw [hm,stripTest_sub hkj ia idb] at hs
    unfold A D at hs
    rw [velocity_pair hkj d iF iH hp hG hS,debit_pair] at hs
    linarith

end LSV.ProductMeasure
