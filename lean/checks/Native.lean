module

public import LSV.MainTheorem
public import LSV.ContinuousCorollary
public import Lane_Flux.OccupationChecks
public import Lane_Identification.FullPathSemantics

public section

/-!
Independent, executable Section 1 consistency check. Retains all the fields of
Coupling, including every-time marginal equality and the common filtration.
The two additional conclusions use the usual local Itô integral on a
deterministic-horizon extension and the unnormalised occupation measures.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set LSV.Statement LSV.Identification LSV.BernsteinGrid
open scoped ENNReal
namespace ReferenceAudit

variable {d r : ℕ} {D : Data d r}

theorem full_input (M : Market D) (N : Factor D) :
    LiftIto M.S D.T M.X M.W (fun t ω ↦ -(D.c (t,M.X t ω))^2/2)
      (fun t ω ↦ D.c (t,M.X t ω)) ∧ FactorIto D N.Y N.noise :=
  ⟨((scalar_iff_ito D.hT.le M.noise M.equation.paths D.cm).mp M.equation).2,
    (factor_iff_ito N.noise).mp N.equation⟩

theorem native_coupling (M : Market D) (N : Factor D)
    (h1 : A1 M N) (h2 : nativeA2 M N) :
    ∃ C : Coupling M N,
      LiftIto C.S D.T C.X C.W
        (fun t ω ↦ -(A D C.R t (C.X t ω) (C.Y t ω))^2/2)
        (fun t ω ↦ A D C.R t (C.X t ω) (C.Y t ω)) ∧
      FactorIto D C.Y C.noise.2.1 ∧
      ((jointOccupation C.S D.T C.X C.Y).withDensity (calibratedWeight D C.R)).fst =
        M.weighted ∧
      (∀ᵐ z ∂M.occupationMeasure, (leverage D C.R z)^2 * (m D C.R z.1 z.2).toReal =
        (D.c z)^2) ∧
      (∀ᵐ z ∂M.occupationMeasure, (∫⁻ y, ENNReal.ofReal ((A D C.R z.1 z.2 y)^2) ∂C.R z) =
        ENNReal.ofReal (D.c z ^ 2)) := by
  obtain ⟨C⟩ := theorem1_1 d r D M N h1 ((a2_iff_native M N).mpr h2)
  exact ⟨C,(coupling_ito C).1,(coupling_ito C).2,calibration_measure C,
    calibration_leverage C, calibration_rows C⟩

#print axioms LSV.Statement.theorem1_1
#print axioms LSV.Statement.corollary_1_2
#print axioms full_input
#print axioms native_coupling
#print axioms LSV.Identification.scalar_iff_ito
#print axioms LSV.Identification.factor_iff_ito
#print axioms LSV.Identification.coupling_ito
#print axioms LSV.BernsteinGrid.a2_iff_native
#print axioms LSV.BernsteinGrid.calibration_measure
#print axioms LSV.BernsteinGrid.calibration_leverage
#print axioms LSV.BernsteinGrid.joint_occupation_law

end ReferenceAudit
