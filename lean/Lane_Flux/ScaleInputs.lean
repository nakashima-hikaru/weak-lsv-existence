module

public import Lane_Flux.ScaleEquations
public import LSV.PathLaw

@[expose] public section

/-!
# Theorem 1.1. Unit-horizon data, market, factor and the two input conditions

Spatial distributions, the activity set, and integrability of the
pathwise weighted factor are transported along the same time change.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal
namespace LSV.BernsteinGrid

variable {a T U : ℝ} {S : Basis} {d r : ℕ}
variable {D : Data d r}

def unitData (D : Data d r) : Data d r where
  hd := D.hd
  hr := D.hr
  T := 1
  hT := zero_lt_one
  x₀ := D.x₀
  y₀ := D.y₀
  ρ := D.ρ
  corr := D.corr
  c := fun p ↦ √D.T * D.c (D.T*p.1,p.2)
  b := fun p i ↦ D.T * D.b (D.T*p.1,p.2) i
  beta := fun p i j ↦ √D.T * D.beta (D.T*p.1,p.2) i j
  G := fun p ↦ D.G (D.T*p.1,p.2)
  cm := measurable_const.mul (D.cm.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd))
  bm := Measurable.of_eval fun i ↦ measurable_const.mul
    ((measurable_pi_apply i).comp (D.bm.comp
      ((measurable_const.mul measurable_fst).prodMk measurable_snd)))
  betam := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_const.mul
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (D.betam.comp
      ((measurable_const.mul measurable_fst).prodMk measurable_snd))))
  Gm := D.Gm.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  c_nonneg := fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (D.c_nonneg _)
  G_nonneg := fun _ ↦ D.G_nonneg _

def unitMarket (M : Market D) : Market (unitData D) where
  S := scaleBasis M.S D.hT
  X := scaleProc D.hT M.X
  W := scaleBrown D.hT M.W
  noise := scaleBrownian D.hT (mul_one D.T) M.noise
  equation := scaleScalar D.hT (mul_one D.T) M.equation

def unitFactor (N : Factor D) : Factor (unitData D) where
  S := scaleBasis N.S D.hT
  Y := scaleProc D.hT N.Y
  B := scaleBrownVec D.hT N.B
  noise := scaleBrownianVec D.hT (mul_one D.T) N.noise
  equation := scaleFactorEq D.hT (mul_one D.T) rfl
    (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) N.equation

lemma unitMarket_law (M : Market D) (t : ℝ) :
    (unitMarket M).μ t = M.μ (D.T*t) := rfl

lemma unitFactor_law (N : Factor D) (t : ℝ) :
    (unitFactor N).η t = N.η (D.T*t) := rfl

lemma unitMarket_energy (M : Market D) (t : ℝ) :
    (∫⁻ x, ENNReal.ofReal ((unitData D).c (t,x)^2) ∂(unitMarket M).μ t) =
      ENNReal.ofReal D.T * ∫⁻ x, ENNReal.ofReal (D.c (D.T*t,x)^2) ∂M.μ (D.T*t) := by
  change (∫⁻ x, ENNReal.ofReal ((√D.T * D.c (D.T*t,x))^2) ∂M.μ (D.T*t)) = _
  simp only [mul_pow,Real.sq_sqrt D.hT.le,ENNReal.ofReal_mul D.hT.le]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

lemma unitMarket_active (M : Market D) :
    (unitMarket M).active = (D.T*·) ⁻¹' M.active := by
  have h : 0 < ENNReal.ofReal D.T := ENNReal.ofReal_pos.mpr D.hT
  have he : (D.T*·) ⁻¹' Ioo 0 D.T = Ioo (0:ℝ) 1 := by
    ext t
    change 0 < D.T*t ∧ D.T*t < D.T ↔ 0 < t ∧ t < 1
    rw [mul_pos_iff_of_pos_left D.hT]
    exact and_congr_right fun _ ↦ by simpa using
      (show D.T*t < D.T*1 ↔ t < 1 from mul_lt_mul_iff_right₀ D.hT)
  ext t
  change t ∈ Ioo (0:ℝ) 1 ∧ 0 < (∫⁻ x, ENNReal.ofReal ((unitData D).c (t,x)^2)
      ∂(unitMarket M).μ t) ↔ t ∈ (D.T*·) ⁻¹' Ioo 0 D.T ∧
      0 < (∫⁻ x, ENNReal.ofReal (D.c (D.T*t,x)^2) ∂M.μ (D.T*t))
  rw [he,unitMarket_energy]
  refine and_congr_right fun _ ↦ ⟨?_,fun hi ↦ ENNReal.mul_pos h.ne' hi.ne'⟩
  intro hi
  apply pos_iff_ne_zero.mpr
  intro hz
  rw [hz,mul_zero] at hi
  exact lt_irrefl _ hi

lemma unitA1 {M : Market D} {N : Factor D} (h : A1 M N) :
    A1 (unitMarket M) (unitFactor N) := by
  unfold A1
  rw [unitMarket_active]
  unfold A1 at h
  have hm := Measure.ae_smul_measure h (ENNReal.ofReal D.T⁻¹)
  rw [← scaleTime_map D.hT M.active,(scaleTime_embedding D.hT).ae_map_iff] at hm
  exact hm

lemma unitA2 {M : Market D} {N : Factor D} (h : A2 M N) :
    A2 (unitMarket M) (unitFactor N) := by
  obtain ⟨γ,hγ,hp,hi⟩ := h
  refine ⟨fun t ↦ γ (D.T*t),hγ.comp (measurable_const_mul _),?_,?_⟩
  · rw [unitMarket_active M]
    exact fun _ ht ↦ hp _ ht
  rw [unitMarket_active M]
  filter_upwards [hi] with ω hω
  let g (t : ℝ) := ENNReal.ofReal (γ t * D.G (t,N.Y t ω))
  change (∫⁻ v in ((D.T*·) ⁻¹' M.active), g (D.T*v)) < ∞
  rw [← (scaleTime_embedding D.hT).lintegral_map g,scaleTime_map D.hT M.active,
    lintegral_smul_measure,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω

end LSV.BernsteinGrid
