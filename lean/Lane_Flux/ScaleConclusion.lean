module

public import Lane_Flux.ScaleRows
public import Lane_Flux.ScaleLaw

@[expose] public section

/-!
# Theorem 1.1. Exact reduction of the stated target to horizon one

The output data are a new coupling on the original time interval.
The unit-horizon existence theorem itself is an input of this reduction,
not an axiom and not asserted by this file.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal
namespace LSV.BernsteinGrid

variable {a T U : ℝ} {S : Basis} {d r : ℕ}
variable {D : Data d r} {M : Market D} {N : Factor D}

lemma restoreFactor {Y : Proc S (Vec d)} {B : Proc S (Vec r)}
    (h : FactorEquation (unitData D) S Y B) :
    FactorEquation D (scaleBasis S (inv_pos.mpr D.hT)) (scaleProc (inv_pos.mpr D.hT) Y)
      (scaleBrownVec (inv_pos.mpr D.hT) B) := by
  refine scaleFactorEq (D := unitData D) (D' := D) (inv_pos.mpr D.hT) (inv_mul_cancel₀ D.hT.ne') rfl ?_ ?_ h
  · intro t y i
    change D.b (t,y) i = D.T⁻¹ * (D.T * D.b (D.T*(D.T⁻¹*t),y) i)
    rw [mul_inv_cancel_left₀ D.hT.ne',inv_mul_cancel_left₀ D.hT.ne']
  · intro t y i j
    change D.beta (t,y) i j = √(D.T⁻¹) * (√D.T * D.beta (D.T*(D.T⁻¹*t),y) i j)
    rw [mul_inv_cancel_left₀ D.hT.ne',Real.sqrt_inv,
      inv_mul_cancel_left₀ (Real.sqrt_pos.mpr D.hT).ne']

lemma restorePrice {X W : Proc S ℝ} {Y : Proc S (Vec d)} {R : Rows d}
    (h : ScalarEquation S (unitData D).T (unitData D).x₀ X W
      (fun t ω ↦ A (unitData D) R t (X t ω) (Y t ω))) :
    ScalarEquation (scaleBasis S (inv_pos.mpr D.hT)) D.T D.x₀
      (scaleProc (inv_pos.mpr D.hT) X) (scaleBrown (inv_pos.mpr D.hT) W)
      (fun t ω ↦ A D (restoreRows D R) t
        (scaleProc (inv_pos.mpr D.hT) X t ω) (scaleProc (inv_pos.mpr D.hT) Y t ω)) := by
  have ht : D.T⁻¹ * D.T = (unitData D).T := inv_mul_cancel₀ D.hT.ne'
  simp_rw [restoreRows_A]
  exact scaleScalar (inv_pos.mpr D.hT) ht h

lemma restoreMarginals (C : Coupling (unitMarket M) (unitFactor N))
    (t : ℝ) (ht : t ∈ Icc 0 D.T) :
    C.S.P.map (C.X (D.T⁻¹*t)) = M.μ t ∧ C.S.P.map (C.Y (D.T⁻¹*t)) = N.η t := by
  have hu : D.T⁻¹ * D.T = (unitData D).T := inv_mul_cancel₀ D.hT.ne'
  have h := C.marginals _ (scaleTime_mem (inv_pos.mpr D.hT) hu ht)
  rw [unitMarket_law,unitFactor_law,mul_inv_cancel_left₀ D.hT.ne'] at h
  exact h

def restoreCoupling (C : Coupling (unitMarket M) (unitFactor N)) : Coupling M N where
  S := scaleBasis C.S (inv_pos.mpr D.hT)
  X := scaleProc (inv_pos.mpr D.hT) C.X
  Y := scaleProc (inv_pos.mpr D.hT) C.Y
  W := scaleBrown (inv_pos.mpr D.hT) C.W
  B := scaleBrownVec (inv_pos.mpr D.hT) C.B
  R := restoreRows D C.R
  rows := restoreSplits C.price.paths.joint C.factor.paths.joint C.rows
  valid := by
    let := C.rows.1
    exact restoreValid C.R C.valid
  meanBorel := by
    let := C.rows.1
    let := restoreRows_markov D C.R
    exact measurable_mean D (restoreRows D C.R)
  diffusionBorel := by
    let := C.rows.1
    let := restoreRows_markov D C.R
    exact measurable_A D (restoreRows D C.R)
  prescribed := restoreInputLaw C.prescribed
  noise := scaleJoint (inv_pos.mpr D.hT) (inv_mul_cancel₀ D.hT.ne') C.noise
  price := restorePrice C.price
  factor := restoreFactor C.factor
  marginals := restoreMarginals C
  martingale := (scaleForward (X := C.X) (inv_pos.mpr D.hT) (inv_mul_cancel₀ D.hT.ne')).trans
    (C.martingale.trans (scaleForward (X := M.X) D.hT (mul_one D.T)))

def UnitTheorem : Prop :=
  ∀ (d r : ℕ) (D : Data d r), D.T = 1 → ∀ (M : Market D) (N : Factor D),
    A1 M N → A2 M N → Nonempty (Coupling M N)

theorem theorem1_1_of_unit (h : UnitTheorem) : Theorem1_1 := by
  intro d r D M N h1 h2
  obtain ⟨C⟩ := h d r (unitData D) rfl (unitMarket M) (unitFactor N) (unitA1 h1) (unitA2 h2)
  exact ⟨restoreCoupling C⟩

theorem theorem1_1_iff_unit : Theorem1_1 ↔ UnitTheorem :=
  ⟨fun h d r D _ ↦ h d r D,theorem1_1_of_unit⟩

end LSV.BernsteinGrid
