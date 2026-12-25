module

public import Lane_RateUI.JointDriver
public import LSV.PathLaw

@[expose] public section

/-! §7–8. Exact law of (Y,B) on continuous path space, not just its one-
dimensional marginals. This provides the input-law clause of the assembly
theorem on the same enlarged basis as the joint Brownian clause. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval
namespace LSV.RateControl
open LSV.Statement LSV.Identification
namespace Input

variable {d r : ℕ} {D : Data d r}

open LSV.GridStop Past LSV.RateControl.Dyadic

variable {N : Factor D} {M : Market D}


variable {ν : Joint d r} {C : Encoding N M}

def projectPath (T : ℝ) (z : Trail d r) : InputPath d r T :=
  ⟨fun t => ((z (time t)).1,(z (time t)).2.1),by
    have h : Continuous (fun t : Icc (0:ℝ) T => z (time t)) :=
      z.continuous.comp (continuous_projIcc.comp continuous_subtype_val)
    exact h.fst.prodMk h.snd.fst⟩

lemma projectPath_meas (T : ℝ) : Measurable (projectPath (d:=d) (r:=r) T) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have h : Measurable (fun z : Trail d r => z (time t)) :=
    ContinuousMap.measurable_eval (time t)
  exact h.fst.prodMk h.snd.fst

lemma projectPath_law (C : Encoding N M) (hT : D.T = 1)
    {Z₀ : N.S.Ω → InputPath d r D.T} (h : Represents N.S D.T N.Y N.B Z₀) :
    (C.Q : Measure (Trail d r)).map (projectPath D.T) = N.S.P.map Z₀ := by
  rw [← C.preserves.map_eq, Measure.map_map (projectPath_meas _) C.measurable]
  have he : projectPath D.T ∘ C.code =ᵐ[law N M] Z₀ ∘ Prod.fst := by
    filter_upwards [C.agrees, Measure.quasiMeasurePreserving_fst.ae h.2] with p hp hz
    apply ContinuousMap.ext
    intro t
    let t' : I := ⟨t,t.property.1,t.property.2.trans hT.le⟩
    change ((C.code p (time t)).1,(C.code p (time t)).2.1) = Z₀ p.1 t
    rw [hz, show time t = t' from time_coe t',hp]
    rfl
  rw [Measure.map_congr he,← Measure.map_map h.1 measurable_fst,
    show (law N M).map Prod.fst = N.S.P from measurePreserving_fst.map_eq]

theorem Limit.sameInput (L : Limit C ν) (hT : D.T = 1) :
    SameInputLaw N (basis ν) (Y ν) (B ν) := by
  obtain ⟨Z₀,hz⟩ := N.represents
  refine ⟨projectPath D.T ∘ basePath ν,Z₀,
    ⟨(projectPath_meas _).comp (base_meas ν),
      Eventually.of_forall fun _ _ => rfl⟩,hz,?_⟩
  rw [← Measure.map_map (projectPath_meas _) (base_meas ν),
    L.basePreserving.map_eq]
  exact projectPath_law C hT hz

theorem Limit.driver (L : Limit C ν) (hT : D.T = 1) :
    SameInputLaw N (basis ν) (Y ν) (B ν) ∧
      IsJointBrownian (basis ν) D.T D.ρ (W D.ρ ν) (B ν) :=
  ⟨L.sameInput hT,L.noise hT⟩

theorem driver_of_grid {q : I → ProbabilityMeasure ℝ} {V : ℕ → Joint d r}
    {φ : ℕ → ℕ} (hT : D.T = 1) (L : ContinuousLimit q C.Q V ν)
    (hm : StrictMono φ) (hg : ∀ n, (hist d r).atGrid C.Q (V n) (φ n)) :
    SameInputLaw N (basis ν) (Y ν) (B ν) ∧
      IsJointBrownian (basis ν) D.T D.ρ (W D.ρ ν) (B ν) :=
  (Limit.of_grid L hm hg).driver hT

end Input
end LSV.RateControl
