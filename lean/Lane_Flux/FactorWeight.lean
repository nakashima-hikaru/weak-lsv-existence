module

public import LSV.PathLaw

@[expose] public section

/-!
# §§6 and 8. The positive Borel factor from the two actual input assumptions

The fixed off-activity value is one. On a zero of γG we likewise use
one, giving a pointwise positive version on every path. This makes (A2)
sufficient for pathwise integrability. The irrelevance of the replacement
on active time sections follows separately from (A1).
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal Classical
namespace LSV.BernsteinGrid

variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
  {γ : ℝ → ℝ} {S : Basis} {Y : Proc S (Vec d)} {U : Proc S ℝ}

def factorWeight (M : Market D) (γ : ℝ → ℝ) (z : ℝ × Vec d) : ℝ :=
  if z.1 ∈ M.active ∧ 0 < γ z.1 * D.G z then γ z.1 * D.G z else 1

lemma factorWeight_meas (M : Market D) (hγ : Measurable γ) :
    Measurable (factorWeight M γ) := by
  have h : Measurable (fun z : ℝ × Vec d ↦ γ z.1 * D.G z) := (hγ.comp measurable_fst).mul D.Gm
  exact Measurable.ite ((measurable_fst (measurable_active M)).inter
    (measurableSet_lt (measurable_const (a := (0:ℝ))) h)) h measurable_const

lemma factorWeight_pos (M : Market D) (γ : ℝ → ℝ) (z : ℝ × Vec d) :
    0 < factorWeight M γ z := by
  unfold factorWeight
  split_ifs with h
  · exact h.2
  · exact zero_lt_one

lemma factorWeight_on {t : ℝ} {y : Vec d} (ht : t ∈ M.active)
    (hp : 0 < γ t) (hg : D.G (t,y) ≠ 0) :
    factorWeight M γ (t,y) = γ t * D.G (t,y) :=
  ite_eq_left ⟨ht,mul_pos hp ((D.G_nonneg _).lt_of_ne hg.symm)⟩

lemma factorWeight_path (hγ : Measurable γ) (hp : ∀ t ∈ M.active, 0 < γ t)
    {y : ℝ → Vec d} (hy : Measurable y)
    (hi : (∫⁻ t in M.active, ENNReal.ofReal (γ t * D.G (t,y t))) < ∞) :
    Integrable (fun t ↦ factorWeight M γ (t,y t)) (dt D.T) := by
  let f (t : ℝ) := γ t * D.G (t,y t)
  have hm : Measurable f := hγ.mul (D.Gm.comp (measurable_id.prodMk hy))
  have hn : 0 ≤ᵐ[volume.restrict M.active] f := by
    filter_upwards [ae_restrict_mem (measurable_active M)] with t ht
    exact mul_nonneg (hp t ht).le (D.G_nonneg _)
  have hf : IntegrableOn f M.active :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr hi⟩
  have hh : Integrable (M.active.indicator f) (dt D.T) :=
    (hf.integrable_indicator (measurable_active M)).mono_measure (Measure.restrict_le_self)
  let : IsFiniteMeasure (dt D.T) := by unfold dt; infer_instance
  have hb : Integrable (fun t ↦ M.active.indicator f t + 1) (dt D.T) :=
    hh.add (integrable_const _)
  refine hb.mono' ((factorWeight_meas M hγ).comp (measurable_id.prodMk hy)).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_pos (factorWeight_pos M γ _)]
  by_cases ht : t ∈ M.active
  · rw [indicator_of_mem ht]
    unfold factorWeight
    split_ifs
    · exact le_add_of_nonneg_right zero_le_one
    · exact le_add_of_nonneg_left (mul_nonneg (hp t ht).le (D.G_nonneg _))
  · simp [factorWeight,ht]

theorem factorWeight_exists (h : A2 M N) :
    ∃ γ : ℝ → ℝ, Measurable γ ∧ (∀ t ∈ M.active, 0 < γ t) ∧
      ∀ᵐ ω ∂N.S.P, Integrable (fun t ↦ factorWeight M γ (t,N.Y t ω)) (dt D.T) := by
  obtain ⟨γ,hγ,hp,hi⟩ := h
  refine ⟨γ,hγ,hp,?_⟩
  filter_upwards [hi] with ω hω
  exact factorWeight_path hγ hp
    (N.equation.paths.joint.comp (measurable_id.prodMk measurable_const)) hω

lemma factorWeight_true (h : A1 M N) (hγ : Measurable γ)
    (hp : ∀ t ∈ M.active, 0 < γ t)
    (hy : Measurable (fun z : ℝ × S.Ω ↦ Y z.1 z.2))
    (hη : ∀ t ∈ Icc 0 D.T, S.P.map (Y t) = N.η t) :
    ∀ᵐ p ∂(dt D.T).prod S.P, p.1 ∈ M.active →
      factorWeight M γ (p.1,Y p.1 p.2) = γ p.1 * D.G (p.1,Y p.1 p.2) := by
  have hme : MeasurableSet {p : ℝ × S.Ω | p.1 ∈ M.active →
      factorWeight M γ (p.1,Y p.1 p.2) = γ p.1 * D.G (p.1,Y p.1 p.2)} :=
    MeasurableSet.imp (measurable_fst (measurable_active M))
      (measurableSet_eq_fun ((factorWeight_meas M hγ).comp (measurable_fst.prodMk hy))
        ((hγ.comp measurable_fst).mul (D.Gm.comp (measurable_fst.prodMk hy))))
  unfold dt
  rw [Measure.ae_prod_iff_ae_ae hme]
  unfold A1 at h
  have he := (ae_restrict_iff' (measurable_active M)).mp h
  filter_upwards [ae_mono Measure.restrict_le_self he] with t ht
  by_cases ht' : t ∈ M.active
  · have h0 := ht ht'
    have hm : Measurable (Y t) := hy.comp (measurable_const.prodMk measurable_id)
    have hg : Measurable (fun y ↦ D.G (t,y)) := D.Gm.comp (measurable_const.prodMk measurable_id)
    rw [← hη t (active_subset M ht'),Measure.map_apply hm
      (measurableSet_eq_fun hg measurable_const)] at h0
    have hg' : ∀ᵐ ω ∂S.P, D.G (t,Y t ω) ≠ 0 := by
      simp only [ae_iff,ne_eq,not_not]
      exact h0
    exact hg'.mono fun ω hω _ ↦ factorWeight_on ht' (hp t ht') hω
  · exact ae_of_all _ fun _ hx ↦ (ht' hx).elim

end LSV.BernsteinGrid
