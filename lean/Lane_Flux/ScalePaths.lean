module

public import Lane_Flux.ScaleTime

@[expose] public section

/-!
# Theorem 1.1. Paths, filtrations and Brownian covariance under a linear time change
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal
namespace LSV.BernsteinGrid

variable {a T U : ℝ} {S : Basis} {d r : ℕ}

def scaleBasis (S : Basis) (ha : 0 < a) : Basis where
  Ω := S.Ω
  meas := S.meas
  P := S.P
  prob := S.prob
  F := ⟨fun t ↦ S.F (a*t),fun _ _ h ↦ S.F.mono (mul_le_mul_of_nonneg_left h ha.le),
    fun _ ↦ S.F.le _⟩

def scaleProc {E : Type} (ha : 0 < a) (X : Proc S E) : Proc (scaleBasis S ha) E :=
  fun t ω ↦ X (a*t) ω

def scaleBrown (ha : 0 < a) (W : Proc S ℝ) : Proc (scaleBasis S ha) ℝ :=
  fun t ω ↦ (√a)⁻¹ * W (a*t) ω

def scaleBrownVec (ha : 0 < a) (B : Proc S (Vec r)) : Proc (scaleBasis S ha) (Vec r) :=
  fun t ω i ↦ (√a)⁻¹ * B (a*t) ω i

lemma scaleTime_mem (ha : 0 < a) (he : a*U = T) :
    MapsTo (a*·) (Icc 0 U) (Icc 0 T) :=
  fun _ ht ↦ ⟨mul_nonneg ha.le ht.1,(mul_le_mul_of_nonneg_left ht.2 ha.le).trans he.le⟩

lemma scalePaths_map {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    [MeasurableSpace E] [MeasurableSpace F] {X : Proc S E} {x : E}
    (ha : 0 < a) (he : a*U = T) (hX : Paths S T X x)
    (f : E → F) (hf : Continuous f) (hm : Measurable f) :
    Paths (scaleBasis S ha) U (fun t ω ↦ f (X (a*t) ω)) (f x) := by
  refine ⟨?_,fun t ht ↦ hm.comp (hX.adapted (a*t) (scaleTime_mem ha he ht)),?_,?_⟩
  · exact hm.comp (hX.joint.comp
      ((measurable_const.mul measurable_fst).prodMk measurable_snd))
  · rw [mul_zero]
    exact hX.starts.mono fun ω hω ↦ congrArg f hω
  · filter_upwards [hX.paths] with ω hω
    exact hf.comp_continuousOn
      (hω.comp (continuous_const.mul continuous_id).continuousOn (scaleTime_mem ha he))

lemma scalePaths {E : Type} [TopologicalSpace E] [MeasurableSpace E] {X : Proc S E} {x : E}
    (ha : 0 < a) (he : a*U = T) (hX : Paths S T X x) :
    Paths (scaleBasis S ha) U (scaleProc ha X) x :=
  scalePaths_map ha he hX id continuous_id measurable_id

lemma scaleGaussian_map (ha : 0 < a) (s t v : ℝ) :
    (gaussianReal 0 (((a*t-a*s)*v).toNNReal)).map ((√a)⁻¹ * ·) =
      gaussianReal 0 (((t-s)*v).toNNReal) := by
  rw [gaussianReal_map_const_mul,mul_zero]
  congr 1
  have hp : ((√a)⁻¹)^2 * ((a*t-a*s)*v) = (t-s)*v := by
    rw [inv_pow,Real.sq_sqrt ha.le,← mul_sub, mul_assoc a,inv_mul_cancel_left₀ ha.ne']
  apply NNReal.eq
  rw [NNReal.coe_mul,NNReal.coe_mk,← Real.coe_toNNReal _ (sq_nonneg ((√a)⁻¹)),
    ← NNReal.coe_mul,← Real.toNNReal_mul (sq_nonneg _),hp]

lemma scaleGaussian {W : Proc S ℝ} {v : ℝ} (ha : 0 < a) (he : a*U = T)
    (hW : GaussianIncrements S T v W) :
    GaussianIncrements (scaleBasis S ha) U v (scaleBrown ha W) := by
  refine ⟨hW.1,?_⟩
  intro s t hs hst ht E hE D hD
  have h := hW.2 (a*s) (a*t) (mul_nonneg ha.le hs)
    (mul_le_mul_of_nonneg_left hst ha.le) ((mul_le_mul_of_nonneg_left ht ha.le).trans he.le)
    E hE (((√a)⁻¹ * ·) ⁻¹' D) ((measurable_const_mul _) hD)
  rw [← scaleGaussian_map ha s t v,Measure.map_apply (measurable_const_mul _) hD]
  simp only [scaleBrown,← mul_sub (√a)⁻¹]
  exact h

lemma scaleBrownian {W : Proc S ℝ} (ha : 0 < a) (he : a*U = T)
    (hW : IsBrownian S T W) : IsBrownian (scaleBasis S ha) U (scaleBrown ha W) := by
  have h := scalePaths_map ha he hW.1 ((√a)⁻¹ * ·) (by fun_prop) (by fun_prop)
  rw [mul_zero] at h
  exact ⟨h,scaleGaussian ha he hW.2⟩

lemma scaleDot (u z : Vec r) (c : ℝ) :
    dot u (fun j ↦ c * z j) = c * dot u z := by
  simp only [dot, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ ↦ mul_left_comm _ _ _)

lemma scaleBrownianVec {B : Proc S (Vec r)} (ha : 0 < a) (he : a*U = T)
    (hB : IsBrownianVec S T B) : IsBrownianVec (scaleBasis S ha) U (scaleBrownVec ha B) := by
  let f : Vec r → Vec r := fun z j ↦ (√a)⁻¹ * z j
  have h := scalePaths_map ha he hB.1 f
    (continuous_pi fun _ ↦ continuous_const.mul (continuous_apply _))
    (Measurable.of_eval fun _ ↦ measurable_const.mul (measurable_pi_apply _))
  have h0 : f 0 = 0 := by ext; simp [f]
  rw [h0] at h
  refine ⟨h,fun u ↦ ?_⟩
  have hp : (fun t ω ↦ dot u (scaleBrownVec ha B t ω)) =
      scaleBrown (S := S) ha (fun t ω ↦ dot u (B t ω)) :=
    funext fun t ↦ funext fun ω ↦ scaleDot u (B (a*t) ω) (√a)⁻¹
  rw [hp]
  exact scaleGaussian ha he (hB.2 u)

lemma scaleJoint {W : Proc S ℝ} {B : Proc S (Vec r)} {ρ : Vec r}
    (ha : 0 < a) (he : a*U = T) (h : IsJointBrownian S T ρ W B) :
    IsJointBrownian (scaleBasis S ha) U ρ (scaleBrown ha W) (scaleBrownVec ha B) := by
  refine ⟨scaleBrownian ha he h.1,scaleBrownianVec ha he h.2.1,?_⟩
  intro w u
  have h' := scaleGaussian ha he (h.2.2 w u)
  have hp : (fun t ω ↦ w * scaleBrown ha W t ω + dot u (scaleBrownVec ha B t ω)) =
      scaleBrown (S := S) ha (fun t ω ↦ w * W t ω + dot u (B t ω)) := by
    funext t ω
    change w * ((√a)⁻¹ * W (a*t) ω) + dot u (fun j ↦ (√a)⁻¹ * B (a*t) ω j) =
      (√a)⁻¹ * (w * W (a*t) ω + dot u (B (a*t) ω))
    rw [scaleDot,mul_add,mul_left_comm]
  rw [hp]
  exact h'

end LSV.BernsteinGrid
