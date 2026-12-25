module

public import Lane_RateUI.JointSpace

@[expose] public section

/-! §7: all scalar projections of the driving pair are Brownian relative
to the joint filtration after completion and right-continuization. -/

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

lemma Limit.lift_fresh (L : Limit C ν) {s : I} {X : Trail d r → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hX : Measurable X)
    (hx : Fresh (C.Q : Measure (Trail d r)) ((hist d r).raw s) X μ) :
    Fresh (P ν) ((hist d r).combined s) (X ∘ Prod.snd) μ := by
  have hx1 : Measurable[(hist d r).lifted 1] (X ∘ (Prod.snd : Sample d r → _)) := by
    intro A hA
    refine ⟨X ⁻¹' A,⟨X ⁻¹' A,hX hA,?_⟩,rfl⟩
    ext z
    simp only [mem_preimage,(hist d r).finish]
  apply L.raw.fresh hx1
  rintro _ ⟨A,hA,rfl⟩ B hB
  have ha := (hist d r).raw.le s A hA
  rw [show Prod.snd ⁻¹' A ∩ (X ∘ (Prod.snd : Sample d r → Trail d r)) ⁻¹' B =
      Prod.snd ⁻¹' (A ∩ X ⁻¹' B) from rfl,
    L.project.measure_preimage (ha.inter (hX hB)).nullMeasurableSet,
    L.project.measure_preimage ha.nullMeasurableSet,hx A hA B hB]

theorem Limit.fresh (L : Limit C ν) (hT : D.T = 1)
    (u : Vec r) (c : ℝ) {s t : I} (hst : s < t) :
    Fresh (basis ν).P ((basis ν).F s)
      (fun ω => linear u c (basePath ν ω t) - linear u c (basePath ν ω s))
      (gaussianReal 0 ((((t:ℝ)-s)*(dot u u+c^2)).toNNReal)) := by
  let X (b : I) (z : Trail d r) := linear u c (z t) - linear u c (z b)
  have hm (b : I) : Measurable (X b) := ((linear_cont u c).measurable.comp
    (ContinuousMap.measurable_eval _)).sub ((linear_cont u c).measurable.comp
      (ContinuousMap.measurable_eval _))
  let μ (b : I) := gaussianReal 0 ((((t:ℝ)-b)*(dot u u+c^2)).toNNReal)
  let : ∀ b, IsProbabilityMeasure (μ b) := fun _ => by unfold μ; infer_instance
  have hx (b : I) (hbt : b ≤ t) :
      Fresh (basis ν).P (fill (P ν) (hist d r).combined b) (X b ∘ basePath ν) (μ b) :=
    fill_fresh (L.lift_fresh (hm b) (C.raw_fresh hT u c hbt))
  have hc (ω : (basis ν).Ω) : Continuous (fun b => X b (basePath ν ω)) :=
    continuous_const.sub ((linear_cont u c).comp (basePath ν ω).continuous)
  change Fresh (basis ν).P (usual (P ν) (hist d r).combined (time s)) (X s ∘ basePath ν) _
  rw [time_coe]
  let : IsProbabilityMeasure (P ν).completion := completion_probability _
  exact fresh_right (Q:=(P ν).completion) (F:=fill (P ν) (hist d r).combined) hst
    (fun b => (hm b).comp (base_meas ν)) hc hx

theorem Limit.increments (L : Limit C ν) (hT : D.T = 1) (u : Vec r) (c : ℝ) :
    GaussianIncrements (basis ν) D.T (dot u u + c^2) (fun t ω => linear u c (val ν t ω)) := by
  refine ⟨add_nonneg (diagonal u) (sq_nonneg c),?_⟩
  intro s t hs hst ht E hE A hA
  rcases hst.eq_or_lt with he | hl
  · subst t
    by_cases h : 0 ∈ A <;> simp [gaussianReal_zero_var, Measure.dirac_apply' _ hA,h]
  let s' : I := ⟨s,hs,(hl.le.trans ht).trans hT.le⟩
  let t' : I := ⟨t,hs.trans hl.le,ht.trans hT.le⟩
  have hi := L.fresh hT u c (show s' < t' from hl) E hE A hA
  have he : time s = s' := time_coe s'
  have ht' : time t = t' := time_coe t'
  simp only [val,he,ht']
  exact hi

def B (ν : Joint d r) (t : ℝ) (ω : (basis ν).Ω) : Vec r := (val ν t ω).2.1

def Y (ν : Joint d r) (t : ℝ) (ω : (basis ν).Ω) : Vec d := (val ν t ω).1

def W (ρ : Vec r) (ν : Joint d r) (t : ℝ) (ω : (basis ν).Ω) : ℝ :=
  linear ρ (blend ρ) (val ν t ω)

lemma Limit.paths (L : Limit C ν)
    {V : Type} [MeasurableSpace V] [TopologicalSpace V] [BorelSpace V]
    {f : State d r → V} (hc : Continuous f) :
    Paths (basis ν) D.T (fun t ω => f (val ν t ω)) (f (D.y₀,0,0)) :=
  ⟨hc.measurable.comp (val_joint ν),fun t _ => hc.measurable.comp (val_adapted ν t),
    L.starts.mono fun _ h => congrArg f h,
    Eventually.of_forall fun ω => (hc.comp (val_cont ν ω)).continuousOn⟩

theorem Limit.noise (L : Limit C ν) (hT : D.T = 1) :
    IsJointBrownian (basis ν) D.T D.ρ (W D.ρ ν) (B ν) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · have h := L.paths (linear_cont D.ρ (blend D.ρ))
    rw [show linear D.ρ (blend D.ρ) (D.y₀,0,0) = 0 by simp [linear,dot]] at h
    exact h
  · have h := L.increments hT D.ρ (blend D.ρ)
    rw [blend_variance D.ρ D.corr] at h
    exact h
  · exact L.paths continuous_snd.fst
  · intro u
    simpa only [linear,zero_mul,add_zero,zero_pow (show (2:ℕ) ≠ 0 by decide),B] using
      L.increments hT u 0
  · intro w u
    simpa only [mix_linear,mix_variance D.ρ D.corr,W,B] using
      L.increments hT (mixed D.ρ w u) (w * blend D.ρ)

end Input
end LSV.RateControl
