module

public import Lane_RateUI.Schedule
public import Lane_RateUI.Fresh
public import Lane_RateUI.Left
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

/-! The canonical limiting space of §7: keep the joint law of the coordinate
and the *whole* base path, complete it and take the right limit.
The stopped-base identity, not mere preservation of the driver marginal,
is the input needed for independence in the enlarged filtration. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval
namespace LSV.RateControl
open LSV.Statement LSV.Identification
namespace Input

variable {d r : ℕ} {D : Data d r}

open LSV.GridStop Past LSV.RateControl.Dyadic

variable {N : Factor D} {M : Market D}


abbrev Sample (d r : ℕ) := SkorokhodD01 × Trail d r
abbrev Joint (d r : ℕ) := ProbabilityMeasure (Sample d r)

structure Limit (C : Encoding N M) (ν : Joint d r) : Prop where
  base : ν.map Prod.snd = C.Q
  raw : Preserves (ν : Measure (Sample d r)) (hist d r).lifted (hist d r).combined

theorem Limit.of_grid {C : Encoding N M} {ν : Joint d r} {q : I → ProbabilityMeasure ℝ}
    {V : ℕ → Joint d r} {φ : ℕ → ℕ}
    (L : ContinuousLimit q C.Q V ν) (hm : StrictMono φ)
    (hg : ∀ n, (hist d r).atGrid C.Q (V n) (φ n)) :
    Limit C ν := ⟨L.base,(hist d r).raw_immersion L hm hg⟩

variable (ν : Joint d r)

abbrev P := (ν : Measure (Sample d r))

def basis : Basis where
  Ω := NullMeasurableSpace (Sample d r) (P ν)
  meas := inferInstance
  P := (P ν).completion
  prob := completion_probability _
  F := {
    seq := fun t => usual (P ν) (hist d r).combined (time t)
    mono' := fun _ _ h => (usual (P ν) (hist d r).combined).mono (monotone_projIcc zero_le_one h)
    le' := fun _ => (usual (P ν) (hist d r).combined).le _ }

def sample : (basis ν).Ω → Sample d r := Past.forget (P ν)

lemma sample_preserving :
    MeasurePreserving (sample ν) (basis ν).P (P ν) := forget_preserving _

def basePath : (basis ν).Ω → Trail d r := Prod.snd ∘ sample ν

lemma base_meas : Measurable (basePath ν) := measurable_snd.comp (sample_preserving ν).measurable

lemma cut_adapted (u : I) :
    Measurable[(basis ν).F (u:ℝ)] ((hist d r).cut u ∘ basePath ν) := by
  have h₁ : Measurable[(hist d r).lifted u] ((hist d r).cut u ∘
      (Prod.snd : Sample d r → Trail d r)) := fun A hA => ⟨_,⟨A,hA,rfl⟩,rfl⟩
  have h₂ := h₁.mono ((hist d r).lifted_le u) le_rfl
  change Measurable[usual (P ν) (hist d r).combined (time u)] _
  rw [time_coe]
  exact h₂.comp (usual_past (P ν) (hist d r).combined u)

def val (t : ℝ) (ω : (basis ν).Ω) : State d r := basePath ν ω (time t)

lemma val_joint :
    Measurable (fun p : ℝ × (basis ν).Ω => val ν p.1 p.2) := by
  have hm : Continuous (fun p : Trail d r × I => p.1 p.2) :=
    continuous_fst.eval continuous_snd
  exact hm.measurable.comp (((base_meas ν).comp measurable_snd).prodMk
    (time_meas.comp measurable_fst))

lemma val_adapted (t : ℝ) : Measurable[(basis ν).F t] (val ν t) := by
  have hm : Continuous (fun z : Trail d r => z (time t)) :=
    continuous_id.eval continuous_const
  have hx : Measurable[(basis ν).F t] ((hist d r).cut (time t) ∘ basePath ν) := by
    have h := cut_adapted ν (time t)
    change Measurable[usual (P ν) (hist d r).combined (time ↑(time t))] _ at h
    rw [time_coe] at h
    exact h
  have he : val ν t = (fun z : Trail d r => z (time t)) ∘
      ((hist d r).cut (time t) ∘ basePath ν) := by
    funext ω
    change basePath ν ω (time t) = basePath ν ω (min (time t) (time t))
    rw [min_self]
  rw [he]
  exact hm.measurable.comp hx

lemma val_cont (ω : (basis ν).Ω) : Continuous (fun t => val ν t ω) :=
  (basePath ν ω).continuous.comp continuous_projIcc

def price (t : ℝ) (ω : (basis ν).Ω) : ℝ := (sample ν ω).1 (time t)

lemma price_joint : Measurable (fun p : ℝ × (basis ν).Ω => price ν p.1 p.2) :=
  joint_eval_measurable.comp
    ((((sample_preserving ν).measurable.comp measurable_snd).fst).prodMk
      (time_meas.comp measurable_fst))

lemma price_adapted (t : ℝ) : Measurable[(basis ν).F t] (price ν t) :=
  ((hist d r).eval_combined (le_refl (time t))).comp
    (usual_past (P ν) (hist d r).combined (time t))

variable {ν} {C : Encoding N M}

lemma Limit.project (L : Limit C ν) :
    MeasurePreserving Prod.snd (P ν) (C.Q : Measure (Trail d r)) := by
  refine ⟨measurable_snd,?_⟩
  exact congrArg (fun q : ProbabilityMeasure (Trail d r) => (q : Measure (Trail d r))) L.base

theorem Limit.basePreserving (L : Limit C ν) :
    MeasurePreserving (basePath ν) (basis ν).P (C.Q : Measure (Trail d r)) :=
  L.project.comp (sample_preserving ν)

lemma Limit.starts (L : Limit C ν) :
    ∀ᵐ ω ∂(basis ν).P, val ν 0 ω = (D.y₀,0,0) := by
  have h0 : time 0 = 0 := time_coe 0
  unfold val
  rw [h0]
  exact L.basePreserving.quasiMeasurePreserving.ae C.starts

end Input
end LSV.RateControl
