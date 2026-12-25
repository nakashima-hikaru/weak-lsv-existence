module

public import Lane_RateUI.FactorDriver
public import Lane_RateUI.PolicyLink

@[expose] public section

/-! §7 end-to-end interface for the actual input laws. From the stochastic
chain data and the delayed policy identities this derives RateUI, the
continuous-limit law and the exact joint driver/input law. No independent
Brownian or conditional expectation assumption is added at the limit. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval
namespace LSV.RateControl
open LSV.Statement LSV.Identification
namespace Input

variable {d r : ℕ} {D : Data d r}

open LSV.GridStop Past LSV.RateControl.Dyadic

variable {N : Factor D} {M : Market D}


open LSV.BernsteinGrid

variable {C : Encoding N M} {ν : Joint d r} {V : ℕ → Joint d r} {q : I → ProbabilityMeasure ℝ}

theorem price_paths (L : ContinuousLimit q C.Q V ν) :
    ∀ᵐ ω ∂(basis ν).P, Continuous (fun t => price ν t ω) ∧
      ∀ t : ℝ, price ν t ω ∈ Icc (0:ℝ) 1 := by
  filter_upwards [(sample_preserving ν).quasiMeasurePreserving.ae L.paths] with ω h
  exact ⟨h.1.comp continuous_projIcc,fun t => h.2 (time t)⟩

theorem price_law (L : ContinuousLimit q C.Q V ν) (t : I) :
    (basis ν).P.map (price ν t) = (q t : Measure ℝ) := by
  let E : Sample d r → ℝ := fun x => x.1 t
  have hm : Measurable E := (SkorokhodD01.measurable_eval t).comp measurable_fst
  have he : price ν t = E ∘ sample ν := by
    funext ω
    change (sample ν ω).1 (time t) = _
    rw [time_coe]
    rfl
  rw [he,← Measure.map_map hm (sample_preserving ν).measurable,(sample_preserving ν).map_eq]
  exact congrArg (fun p : ProbabilityMeasure ℝ => (p : Measure ℝ)) (L.marginals t)

theorem feed_identity (f : Feed C) (h : A1 M N) (hT : D.T = 1) (J : Limit C ν) :
    ∀ᵐ p ∂(dt D.T).prod (basis ν).P, p.1 ∈ M.active →
      f.v (basePath ν p.2) p.1 = f.γ p.1 * D.G (p.1,Y ν p.1 p.2) :=
  factorWeight_true (S:=basis ν) (Y:=Y ν) h f.measurable f.active (val_joint ν).fst
    (J.sameInput hT).marginal

section Extract

variable {A : ℕ → Type*} [∀ j, MeasurableSpace (A j)]
  {μ : (j : ℕ) → Measure (A j)} [∀ j, IsProbabilityMeasure (μ j)]
  {ℱ : (j : ℕ) → Filtration I (inferInstance : MeasurableSpace (A j))}
  {X : (j : ℕ) → A j → SkorokhodD01}
  {b : (j : ℕ) → A j → Trail d r}
  {J : ℕ → Type*} [∀ j, Fintype (J j)] [∀ j, MeasurableSpace (J j)]
  [∀ j, MeasurableSingletonClass (J j)]
  {R : Reference} {G : ∀ j, Grid R j (J j)}

theorem Feed.extract (f : Feed C) (hT : D.T = 1)
    (hb : ∀ j, MeasurePreserving (b j) (μ j) (C.Q : Measure (Trail d r)))
    (H : ∀ j, Chain (G j) (μ j) (ℱ j) (X j) f.v (b j))
    (hg : ∀ j, (hist d r).atGrid C.Q (jointLaw (μ j) (X j) (b j)) j) :
    RateUI (fun j => (H j).dyn) ∧ BracketUI (fun j => (H j).dyn) ∧
    ∃ (ν : Joint d r) (φ : ℕ → ℕ), StrictMono φ ∧
      ContinuousLimit (fun t => R.q t) C.Q
        (fun k => jointLaw (μ (φ k)) (X (φ k)) (b (φ k))) ν ∧
      Limit C ν ∧ SameInputLaw N (basis ν) (Y ν) (B ν) ∧
      IsJointBrownian (basis ν) D.T D.ρ (W D.ρ ν) (B ν) := by
  obtain ⟨hd,ha,ν,φ,hm,L⟩ := R.limit_of_chain f.v f.known f.pos f.finite hb H
  have hs : Limit C ν := Limit.of_grid L hm (fun k => hg (φ k))
  exact ⟨hd,ha,ν,φ,hm,L,hs,hs.driver hT⟩

end Extract
end Input
end LSV.RateControl
