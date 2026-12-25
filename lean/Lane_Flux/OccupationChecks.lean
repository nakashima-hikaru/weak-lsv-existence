module

public import Lane_Flux.StatementChecks

@[expose] public section

/-!
# §1. Occupation integrals and the leverage identity
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal Classical
namespace LSV.BernsteinGrid

variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
  {γ : ℝ → ℝ} {S : Basis} {Y : Proc S (Vec d)} {U : Proc S ℝ}

lemma integral_set_membership {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) {A : Set β} (hA : MeasurableSet A) (μ : Measure α) :
    μ (f ⁻¹' A) = ∫⁻ a, A.indicator (fun _ ↦ (1:ℝ≥0∞)) (f a) ∂μ := by
  rw [← lintegral_indicator_one (hf hA)]
  exact lintegral_congr (fun a ↦ by simp [Set.indicator])

lemma occupation_law {α : Type} [MeasurableSpace α] {X : Proc S α}
    (T : ℝ) (hX : Measurable (fun p : ℝ × S.Ω ↦ X p.1 p.2))
    {A : Set (ℝ × α)} (hA : MeasurableSet A) :
    occupation S T X A =
      ∫⁻ t in Icc 0 T, ∫⁻ x, A.indicator (fun _ ↦ (1:ℝ≥0∞)) (t,x) ∂S.P.map (X t) := by
  have h := measurable_fst.prodMk hX
  rw [occupation, Measure.map_apply h hA, Measure.prod_apply (h hA), dt,
    restrict_Ioc_eq_restrict_Icc]
  refine lintegral_congr fun t ↦ ?_
  have ht : Measurable (X t) := hX.comp measurable_prodMk_left
  rw [← integral_set_membership (measurable_prodMk_left (x := t)) hA,
    Measure.map_apply ht (measurable_prodMk_left hA)]
  rfl

theorem market_occupation_law (M : Market D) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    M.occupationMeasure A =
      ∫⁻ t in Icc 0 D.T, ∫⁻ x, A.indicator (fun _ ↦ (1:ℝ≥0∞)) (t,x) ∂M.μ t :=
  occupation_law D.T M.equation.paths.joint hA

theorem factor_occupation_law (N : Factor D) {A : Set (ℝ × Vec d)} (hA : MeasurableSet A) :
    N.occupationMeasure A =
      ∫⁻ t in Icc 0 D.T, ∫⁻ y, A.indicator (fun _ ↦ (1:ℝ≥0∞)) (t,y) ∂N.η t :=
  occupation_law D.T N.equation.paths.joint hA

theorem joint_occupation_law (C : Coupling M N) {A : Set ((ℝ × ℝ) × Vec d)}
    (hA : MeasurableSet A) :
    jointOccupation C.S D.T C.X C.Y A =
      ∫⁻ ω, ∫⁻ t in Icc 0 D.T,
        A.indicator (fun _ ↦ (1:ℝ≥0∞)) ((t,C.X t ω),C.Y t ω) ∂volume ∂C.S.P := by
  let := finite_dt D.T
  have h := (measurable_fst.prodMk C.price.paths.joint).prodMk C.factor.paths.joint
  rw [jointOccupation, Measure.map_apply h hA, Measure.prod_apply_symm (h hA), dt,
    restrict_Ioc_eq_restrict_Icc]
  exact lintegral_congr fun ω ↦ integral_set_membership
    (h.comp (measurable_prodMk_right (y:=ω))) hA _

def leverage (D : Data d r) (R : Rows d) (z : ℝ × ℝ) : ℝ :=
  D.c z / Real.sqrt (m D R z.1 z.2).toReal

theorem leverage_meas (D : Data d r) (R : Rows d) [IsMarkovKernel R] :
    Measurable (leverage D R) :=
  D.cm.div (measurable_mean D R).ennreal_toReal.sqrt

theorem leverage_nonneg (D : Data d r) (R : Rows d) (z : ℝ × ℝ) :
    0 ≤ leverage D R z :=
  div_nonneg (D.c_nonneg _) (Real.sqrt_nonneg _)

theorem leverage_zero (D : Data d r) (R : Rows d) (z : ℝ × ℝ)
    (h : D.c z = 0 ∨ m D R z.1 z.2 = 0 ∨ m D R z.1 z.2 = ∞) :
    leverage D R z = 0 := by
  rcases h with h | h | h <;> simp [leverage,h]

theorem coefficient_leverage (D : Data d r) (R : Rows d) (t x : ℝ) (y : Vec d) :
    A D R t x y = leverage D R (t,x) * Real.sqrt (D.G (t,y)) := by
  rw [A, leverage, Real.sqrt_div (D.G_nonneg _), div_mul_eq_mul_div, mul_div_assoc]

theorem calibration_leverage (C : Coupling M N) :
    ∀ᵐ z ∂M.occupationMeasure,
      (leverage D C.R z)^2 * (m D C.R z.1 z.2).toReal = (D.c z)^2 := by
  have h := C.valid
  rw [ValidRows, Market.weighted, ae_withDensity_iff (D.cm.pow_const 2).ennreal_ofReal] at h
  filter_upwards [h] with z hz
  by_cases hc : D.c z = 0
  · simp [leverage,hc]
  obtain ⟨hp,hf⟩ := hz (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_iff.mpr hc))
  rw [leverage,div_pow,Real.sq_sqrt ENNReal.toReal_nonneg,
    div_mul_cancel₀ _ (ENNReal.toReal_pos hp.ne' hf.ne).ne']

end LSV.BernsteinGrid
