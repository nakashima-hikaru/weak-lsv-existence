module

public import Lane_Flux.ScaleInputs

@[expose] public section

/-!
# Theorem 1.1. Transport of the whole continuous factor-driver law
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal
namespace LSV.BernsteinGrid

variable {a T U : ℝ} {S : Basis} {d r : ℕ}
variable {D : Data d r}

def scaleInterval (ha : 0 < a) (he : a*U = T) : Icc 0 U → Icc 0 T :=
  fun t ↦ ⟨a*t.val,scaleTime_mem ha he t.property⟩

lemma scaleInterval_continuous (ha : 0 < a) (he : a*U = T) :
    Continuous (scaleInterval ha he) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

def scaleInputPath (ha : 0 < a) (he : a*U = T) (Z : InputPath d r T) : InputPath d r U :=
  ⟨fun t ↦ ((Z (scaleInterval ha he t)).1,(√a)⁻¹ • (Z (scaleInterval ha he t)).2),
    let hz := Z.continuous.comp (scaleInterval_continuous ha he)
    hz.fst.prodMk (hz.snd.const_smul ((√a)⁻¹))⟩

lemma scaleInputPath_meas (ha : 0 < a) (he : a*U = T) :
    Measurable (scaleInputPath (d := d) (r := r) ha he) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have h : Continuous (fun z : InputPath d r T ↦ z (scaleInterval ha he t)) :=
    continuous_id.eval continuous_const
  exact (h.fst.prodMk (h.snd.const_smul ((√a)⁻¹))).measurable

lemma scaleRepresents {Y : Proc S (Vec d)} {B : Proc S (Vec r)} {Z : S.Ω → InputPath d r T}
    (ha : 0 < a) (he : a*U = T) (h : Represents S T Y B Z) :
    Represents (scaleBasis S ha) U (scaleProc ha Y) (scaleBrownVec ha B)
      (scaleInputPath ha he ∘ Z) := by
  refine ⟨(scaleInputPath_meas ha he).comp h.1,?_⟩
  filter_upwards [h.2] with ω hω t
  exact congrArg (fun z : Vec d × Vec r ↦ (z.1,(√a)⁻¹ • z.2))
    (hω (scaleInterval ha he t))

lemma restoreInputLaw {N : Factor D} {Y : Proc S (Vec d)} {B : Proc S (Vec r)}
    (h : SameInputLaw (unitFactor N) S Y B) :
    SameInputLaw N (scaleBasis S (inv_pos.mpr D.hT)) (scaleProc (inv_pos.mpr D.hT) Y)
      (scaleBrownVec (inv_pos.mpr D.hT) B) := by
  obtain ⟨Z,Z₀,hz,h₀,he⟩ := h
  have ha := inv_pos.mpr D.hT
  have ht : D.T⁻¹ * D.T = (unitData D).T := inv_mul_cancel₀ D.hT.ne'
  have hm := scaleInputPath_meas (d := d) (r := r) ha ht
  refine ⟨scaleInputPath ha ht ∘ Z,scaleInputPath ha ht ∘ Z₀,
    scaleRepresents ha ht hz,⟨hm.comp h₀.1,?_⟩,?_⟩
  · filter_upwards [h₀.2] with ω hω t
    have hq := congrArg (fun p : Vec d × Vec r ↦ (p.1,(√(D.T⁻¹))⁻¹ • p.2))
      (hω (scaleInterval ha ht t))
    refine hq.trans ?_
    change (N.Y (D.T*(D.T⁻¹*t.val)) ω,
      (√(D.T⁻¹))⁻¹ • ((√D.T)⁻¹ • N.B (D.T*(D.T⁻¹*t.val)) ω)) =
      (N.Y t.val ω,N.B t.val ω)
    rw [mul_inv_cancel_left₀ D.hT.ne',Real.sqrt_inv,inv_inv,
      smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr D.hT).ne',one_smul]
  · change S.P.map (scaleInputPath ha ht ∘ Z) =
      (unitFactor N).S.P.map (scaleInputPath ha ht ∘ Z₀)
    rw [← Measure.map_map hm hz.1,← Measure.map_map hm h₀.1,he]

end LSV.BernsteinGrid
