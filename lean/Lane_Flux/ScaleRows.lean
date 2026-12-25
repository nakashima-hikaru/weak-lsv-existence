module

public import Lane_Flux.ScaleOccupation

@[expose] public section

/-!
# Theorem 1.1. Returning the rows and their conditional mean to the actual clock

The equalities are for the Borel measures from Splits. The proof of
validity works through the equivalent a.e. active-row condition, so it
does not require global finiteness of the market c²-occupation.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal
namespace LSV.BernsteinGrid

variable {a T U : ℝ} {S : Basis} {d r : ℕ}
variable {D : Data d r}

def restoreRows (D : Data d r) (R : Rows d) : Rows d :=
  R.comap (scalePair (inv_pos.mpr D.hT)) (scalePair (inv_pos.mpr D.hT)).measurable

lemma restoreRows_markov (D : Data d r) (R : Rows d) [IsMarkovKernel R] :
    IsMarkovKernel (restoreRows D R) := by
  unfold restoreRows
  infer_instance

lemma restoreRows_mean (D : Data d r) (R : Rows d) (t x : ℝ) :
    m D (restoreRows D R) t x = m (unitData D) R (D.T⁻¹*t) x := by
  change (∫⁻ y, ENNReal.ofReal (D.G (t,y)) ∂R (D.T⁻¹*t,x)) =
    ∫⁻ y, ENNReal.ofReal (D.G (D.T*(D.T⁻¹*t),y)) ∂R (D.T⁻¹*t,x)
  rw [mul_inv_cancel_left₀ D.hT.ne']

lemma restoreRows_A (D : Data d r) (R : Rows d) (t x : ℝ) (y : Vec d) :
    A D (restoreRows D R) t x y = √(D.T⁻¹) * A (unitData D) R (D.T⁻¹*t) x y := by
  unfold A
  rw [restoreRows_mean,Real.sqrt_inv]
  change D.c (t,x) * √(D.G (t,y) / (m (unitData D) R (D.T⁻¹*t) x).toReal) =
    (√D.T)⁻¹ * (√D.T * D.c (D.T*(D.T⁻¹*t),x) *
      √(D.G (D.T*(D.T⁻¹*t),y) / (m (unitData D) R (D.T⁻¹*t) x).toReal))
  rw [mul_inv_cancel_left₀ D.hT.ne',mul_assoc (√D.T),
    inv_mul_cancel_left₀ (Real.sqrt_pos.mpr D.hT).ne']

lemma restoreMarket_map (M : Market D) :
    M.occupationMeasure.map (scalePair (inv_pos.mpr D.hT)) =
      ENNReal.ofReal (D.T⁻¹)⁻¹ • (unitMarket M).occupationMeasure := by
  have h := scaleOccupation (S := (unitMarket M).S) (X := (unitMarket M).X)
    (inv_pos.mpr D.hT) (inv_mul_cancel₀ D.hT.ne') (unitMarket M).equation.paths.joint
  have he : M.occupationMeasure =
      occupation (scaleBasis (unitMarket M).S (inv_pos.mpr D.hT)) D.T
        (scaleProc (inv_pos.mpr D.hT) (unitMarket M).X) := by
    change ((dt D.T).prod M.S.P).map (fun p ↦ (p.1,M.X p.1 p.2)) =
      ((dt D.T).prod M.S.P).map (fun p ↦ (p.1,M.X (D.T*(D.T⁻¹*p.1)) p.2))
    simp only [mul_inv_cancel_left₀ D.hT.ne']
  rw [he]
  exact h

lemma restoreSplits {M : Market D} {R : Rows d} {X : Proc S ℝ} {Y : Proc S (Vec d)}
    (hx : Measurable (fun z : ℝ × S.Ω ↦ X z.1 z.2))
    (hy : Measurable (fun z : ℝ × S.Ω ↦ Y z.1 z.2))
    (h : Splits (unitMarket M) S X Y R) :
    Splits M (scaleBasis S (inv_pos.mpr D.hT)) (scaleProc (inv_pos.mpr D.hT) X)
      (scaleProc (inv_pos.mpr D.hT) Y) (restoreRows D R) := by
  let := h.1
  let := finite_marketOcc M
  let := finite_marketOcc (unitMarket M)
  refine ⟨restoreRows_markov D R,?_⟩
  apply ((scalePair (E := ℝ) (inv_pos.mpr D.hT)).prodCongr
    (MeasurableEquiv.refl (Vec d))).measurableEmbedding.map_injective
  have he : D.T⁻¹ * D.T = (unitData D).T := inv_mul_cancel₀ D.hT.ne'
  rw [scaleJointOccupation (inv_pos.mpr D.hT) he hx hy,h.2,restoreRows,
    scaleKernel_map,restoreMarket_map,Measure.compProd_smul_left]

lemma restoreValid {M : Market D} (R : Rows d) [IsMarkovKernel R]
    (h : ValidRows (unitMarket M) R) : ValidRows M (restoreRows D R) := by
  let := restoreRows_markov D R
  apply (valid_iff M (restoreRows D R)).mpr
  have hp := (valid_iff (unitMarket M) R).mp h
  unfold ActiveRows at hp
  have hm := Measure.ae_smul_measure hp (ENNReal.ofReal (D.T⁻¹)⁻¹)
  have he : D.T⁻¹ * D.T = (unitData D).T := inv_mul_cancel₀ D.hT.ne'
  rw [← scaleTime_prod (inv_pos.mpr D.hT) he (unitMarket M).S.P,
    (scalePair (inv_pos.mpr D.hT)).measurableEmbedding.ae_map_iff] at hm
  unfold ActiveRows
  filter_upwards [hm] with p hp' hc
  rw [restoreRows_mean]
  change √D.T * D.c (D.T*(D.T⁻¹*p.1),M.X (D.T*(D.T⁻¹*p.1)) p.2) ≠ 0 →
    0 < m (unitData D) R (D.T⁻¹*p.1) (M.X (D.T*(D.T⁻¹*p.1)) p.2) ∧
    m (unitData D) R (D.T⁻¹*p.1) (M.X (D.T*(D.T⁻¹*p.1)) p.2) < ∞ at hp'
  rw [mul_inv_cancel_left₀ D.hT.ne'] at hp'
  exact hp' (mul_ne_zero (Real.sqrt_pos.mpr D.hT).ne' hc)

end LSV.BernsteinGrid
