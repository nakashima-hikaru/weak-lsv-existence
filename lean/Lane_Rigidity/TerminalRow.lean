/-
Disintegrate the genuine limiting joint occupation. Only the base law
and the time--state law are fixed. The label is normalized to 1 off
its positive version; no integrability of the level under the entire
occupation is needed.
-/
module

public import Lane_Rigidity.ApproxInputs

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology unitInterval BoundedContinuousFunction

namespace LSV.GridKernel
open Young BernsteinGrid RigidityGrid RateControl RateApprox GridStop

def positive (x : ℝ) : V :=
  ⟨if 0 < x then x else 1,by
    change (0:ℝ) < if 0 < x then x else 1
    split <;> first | assumption | exact zero_lt_one⟩

theorem positive_meas : Measurable positive :=
  (Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_id measurable_const).subtype_mk

theorem positive_value {x : ℝ} (hx : 0 < x) : (positive x).val = x :=
  ite_eq_left hx

def conditioned (L : Measure (ST × V)) [IsFiniteMeasure L] : Kernel ST V := by
  letI : PolishSpace V := isOpen_Ioi.polishSpace
  exact L.condKernel

instance conditioned_markov (L : Measure (ST × V)) [IsFiniteMeasure L] :
    IsMarkovKernel (conditioned L) := by
  let : PolishSpace V := isOpen_Ioi.polishSpace
  change IsMarkovKernel L.condKernel
  infer_instance

theorem conditioned_joint (L : Measure (ST × V)) [IsFiniteMeasure L] :
    L.fst ⊗ₘ conditioned L = L := by
  let : PolishSpace V := isOpen_Ioi.polishSpace
  exact L.disintegrate L.condKernel

variable {Z : Type*} [MeasurableSpace Z] {qZ : Measure Z} {R : Reference}
    {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
    {b : E → Z} {U : E × ℝ → ℝ} {S : Steps qZ}

def limitLabel (S : Steps qZ) (b : E → Z) (w : E × ℝ) := positive (factorAt S b w)

theorem limitLabel_meas (S : Steps qZ) (hb : Measurable b) : Measurable (limitLabel S b) :=
  positive_meas.comp (factorAt_meas S hb)

theorem limitLabel_value (S : Steps qZ) (hb : MeasurePreserving b P qZ) :
    (fun w => (limitLabel S b w).val) =ᵐ[P.prod dt₁] factorAt S b := by
  have h := (hb.prod (MeasurePreserving.id dt₁)).quasiMeasurePreserving.ae S.positive_v
  exact h.mono fun _ hw => positive_value hw

def joint (S : Steps qZ) (P : Measure E) (b : E → Z) (U : E × ℝ → ℝ) : Measure (ST × V) :=
  (P.prod dt₁).map (fun w => ((w.2,U w),limitLabel S b w))

instance joint_finite (S : Steps qZ) (P : Measure E) [IsProbabilityMeasure P]
    (b : E → Z) (U : E × ℝ → ℝ) : IsFiniteMeasure (joint S P b U) := by
  unfold joint
  infer_instance

def limitRow (S : Steps qZ) (P : Measure E) [IsProbabilityMeasure P]
    (b : E → Z) (U : E × ℝ → ℝ) : Kernel ST V := conditioned (joint S P b U)

instance limitRow_markov (S : Steps qZ) (P : Measure E) [IsProbabilityMeasure P]
    (b : E → Z) (U : E × ℝ → ℝ) : IsMarkovKernel (limitRow S P b U) :=
  conditioned_markov _

theorem limitRow_joint (S : Steps qZ) (hb : Measurable b) (hU : Measurable U)
    (hP : (P.prod dt₁).map (fun w => (w.2,U w)) = R.law) :
    joint S P b U = R.law ⊗ₘ limitRow S P b U := by
  have hm : (joint S P b U).fst = R.law :=
    (Measure.fst_map_prodMk (measurable_snd.prodMk hU) (limitLabel_meas S hb)).trans hP
  exact (conditioned_joint _).symm.trans (congrArg (fun μ => μ ⊗ₘ limitRow S P b U) hm)

def limitDrift (R : Reference) (S : Steps qZ) (P : Measure E) [IsProbabilityMeasure P]
    (b : E → Z) (U : E × ℝ → ℝ) (w : E × ℝ) :=
  rowRate (active R) (limitRow S P b U) ((w.2,U w),limitLabel S b w)

theorem limitDrift_ae (R : Reference) (S : Steps qZ) (hb : MeasurePreserving b P qZ)
    (U : E × ℝ → ℝ) :
    limitDrift R S P b U =ᵐ[P.prod dt₁] fun w =>
      active R (w.2,U w) * S.v (b w.1) w.2 / meanVersion (active R) (limitRow S P b U) (w.2,U w) := by
  filter_upwards [limitLabel_value S hb] with w hw
  exact congrArg (fun a => active R (w.2,U w) * a /
    meanVersion (active R) (limitRow S P b U) (w.2,U w)) hw

end LSV.GridKernel
