/-
Theorem 1.1, §1 and Corollary 1.2. Extended rather than real integrals
are needed for the active set and the mean of a row. There is no moment
assumption on the mixture of the rows.
-/
module

public import LSV.Statement
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace LSV.Statement

variable {d r : ℕ} {D : Data d r}

/-- The activity set is Borel even if c² has no finite expectation. -/
theorem measurable_active (M : Market D) : MeasurableSet M.active := by
  have h : Measurable (fun p : ℝ × M.S.Ω =>
      ENNReal.ofReal (D.c (p.1,M.X p.1 p.2)^2)) :=
    ((D.cm.comp (measurable_fst.prodMk M.equation.paths.joint)).pow_const 2).ennreal_ofReal
  have he (t : ℝ) : (∫⁻ x, ENNReal.ofReal (D.c (t,x)^2) ∂M.μ t) =
      ∫⁻ ω, ENNReal.ofReal (D.c (t,M.X t ω)^2) ∂M.S.P := by
    exact lintegral_map ((D.cm.comp measurable_prodMk_left).pow_const 2).ennreal_ofReal
      (M.equation.paths.joint.comp measurable_prodMk_left)
  unfold Market.active
  simp_rw [he]
  exact measurableSet_Ioo.inter (measurableSet_lt measurable_const
    (h.lintegral_prod_right' (ν := M.S.P)))

theorem measurable_mean (D : Data d r) (R : Rows d) [IsMarkovKernel R] :
    Measurable (fun p : ℝ × ℝ => m D R p.1 p.2) := by
  have h : Measurable (fun p : (ℝ × ℝ) × Vec d => ENNReal.ofReal (D.G (p.1.1,p.2))) :=
    (D.Gm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
  exact h.lintegral_kernel_prod_right' (κ := R)

theorem measurable_A (D : Data d r) (R : Rows d) [IsMarkovKernel R] :
    Measurable (fun p : ℝ × ℝ × Vec d => A D R p.1 p.2.1 p.2.2) := by
  have htx : Measurable (fun p : ℝ × ℝ × Vec d => (p.1,p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hty : Measurable (fun p : ℝ × ℝ × Vec d => (p.1,p.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  exact (D.cm.comp htx).mul ((D.Gm.comp hty).div
    (((measurable_mean D R).comp htx).ennreal_toReal)).sqrt

theorem A_zero (D : Data d r) (R : Rows d) (t x : ℝ) (y : Vec d)
    (h : D.c (t,x) = 0 ∨ m D R t x = 0 ∨ m D R t x = ∞) :
    A D R t x y = 0 := by
  rcases h with h|h|h <;> simp [A,h]

/-- The normalized coefficient has exactly the requested conditional
variance on each valid row. -/
theorem projected_variance (D : Data d r) (R : Rows d) (t x : ℝ)
    (h : D.c (t,x) ≠ 0 → 0 < m D R t x ∧ m D R t x < ∞) :
    (∫⁻ y, ENNReal.ofReal ((A D R t x y)^2) ∂R (t,x)) =
      ENNReal.ofReal (D.c (t,x)^2) := by
  by_cases hc : D.c (t,x) = 0
  · simp [A,hc]
  obtain ⟨hp, hf⟩ := h hc
  have hr := ENNReal.toReal_pos hp.ne' hf.ne
  have he (y : Vec d) : (A D R t x y)^2 =
      (D.c (t,x)^2 / (m D R t x).toReal) * D.G (t,y) := by
    rw [A, mul_pow, Real.sq_sqrt (div_nonneg (D.G_nonneg _) hr.le)]
    ring
  have hk : 0 ≤ D.c (t,x)^2 / (m D R t x).toReal :=
    div_nonneg (sq_nonneg _) hr.le
  simp_rw [he, ENNReal.ofReal_mul hk]
  have hG : Measurable (fun y : Vec d => ENNReal.ofReal (D.G (t,y))) :=
    (D.Gm.comp measurable_prodMk_left).ennreal_ofReal
  rw [lintegral_const_mul _ hG,
    ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_toReal hf.ne]
  exact ENNReal.div_mul_cancel hp.ne' hf.ne

theorem calibrated_ae {M : Market D} {R : Rows d} (h : ActiveRows M R) :
    ∀ᵐ p ∂(dt D.T).prod M.S.P,
      (∫⁻ y, ENNReal.ofReal ((A D R p.1 (M.X p.1 p.2) y)^2) ∂R (p.1, M.X p.1 p.2))
        = ENNReal.ofReal (D.c (p.1,M.X p.1 p.2)^2) :=
  h.mono (fun _p hp => projected_variance D R _ _ hp)

theorem active_subset (M : Market D) : M.active ⊆ Icc 0 D.T :=
  fun _ ht => ⟨ht.1.1.le,ht.1.2.le⟩

/-- Corollary 1.2, the full variance hypotheses (not the main existence
result). The witness γ = 1 is deterministic and independent of the path. -/
theorem corollary_1_2_inputs (M : Market D) (N : Factor D)
    (hp : ∀ t ∈ Icc 0 D.T, ∀ y, 0 < D.G (t,y))
    (hc : ContinuousOn D.G ((Icc 0 D.T) ×ˢ (univ : Set (Vec d)))) :
    A1 M N ∧ A2 M N := by
  constructor
  · unfold A1
    filter_upwards [ae_restrict_mem (measurable_active M)] with t ht
    have he : {y | D.G (t,y) = 0} = ∅ :=
      Set.eq_empty_of_forall_notMem (fun y => (hp t (active_subset M ht) y).ne')
    rw [he, measure_empty]
  · refine ⟨fun _ => 1, measurable_const, fun _ _ => zero_lt_one, ?_⟩
    filter_upwards [N.equation.paths.paths] with ω hω
    have hcont : ContinuousOn (fun t => D.G (t, N.Y t ω)) (Icc 0 D.T) :=
      hc.comp (continuousOn_id.prodMk hω) (fun _ ht => ⟨ht,mem_univ _⟩)
    have hi : IntegrableOn (fun t => D.G (t, N.Y t ω)) M.active volume :=
      hcont.integrableOn_Icc.mono_set (active_subset M)
    simp only [one_mul]
    exact (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall (fun t => D.G_nonneg (t, N.Y t ω)))).mp hi.hasFiniteIntegral

end LSV.Statement
