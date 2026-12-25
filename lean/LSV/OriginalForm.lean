module

public import Lane_Identification.UsualExistence
public import Lane_Flux.StatementChecks

@[expose] public section

/-! An entry point written using the local Itô API, a positive
Borel function on the active set itself, and a positive-measure
calibration identity. The proof of Theorem 1.1 does not depend on
this reformulation. -/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace LSV.Statement
open LSV.Identification LSV.BernsteinGrid

/-- Original-domain formulation. The equality of projected variance
measures is valid even if the total weighted mass is infinite. -/
theorem paper_form {d r : ℕ} {D : Data d r} {S₁ S₂ : Basis}
    {X W : Proc S₁ ℝ} {Y : Proc S₂ (Vec d)} {B : Proc S₂ (Vec r)}
    (hw : IsBrownian S₁ D.T W) (hb : IsBrownianVec S₂ D.T B)
    (hx : Paths S₁ D.T X D.x₀)
    (hxe : LiftIto S₁ D.T X W (fun s ω => -(D.c (s,X s ω))^2/2)
      (fun s ω => D.c (s,X s ω))) (hye : FactorIto D Y hb) :
    let M : Market D := ⟨S₁,X,W,hw,
      (scalar_iff_ito D.hT.le hw hx D.cm).mpr ⟨hx,hxe⟩⟩
    let N : Factor D := ⟨S₂,Y,B,hb,(factor_iff_ito hb).mpr hye⟩
    A1 M N → nativeA2 M N →
    ∃ C : Coupling M N, JointIntegralIdentity C ∧
      ((jointOccupation C.S D.T C.X C.Y).withDensity (calibratedWeight D C.R)).fst =
        M.weighted := by
  intro M N h₁ h₂
  obtain ⟨C,hC⟩ := usual_weak_existence (D:=D) hw hb hx hxe hye h₁
    ((a2_iff_native M N).mpr h₂)
  exact ⟨C,hC,calibration_measure C⟩

end LSV.Statement
