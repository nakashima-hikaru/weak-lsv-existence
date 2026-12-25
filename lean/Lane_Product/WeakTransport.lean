module

public import Lane_Product.CenteredLimit
public import Lane_Product.RowWeights
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section

/-!
# §8. Transporting weak-star limits through moving grid densities.

Use a Radon–Nikodym change of tests.  The reference flux density of
the limit is needed, but absolute continuity of the grid measures with
respect to the limiting flux is not.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace LSV.ProductMeasure

variable {α : Type*} [MeasurableSpace α] {μ Λ ν : Measure α}
  {pj Fj Bj : ℕ → α → ℝ} {p F B : α → ℝ}

theorem RowWeakStar.rebase [IsFiniteMeasure Λ] [IsFiniteMeasure ν]
    (hw : RowWeakStar Λ pj p) (hν : ν ≪ Λ) : RowWeakStar ν pj p := by
  intro ζ hζ
  have h := hw _ ((integrable_toReal_rnDeriv_mul_iff hν).mpr hζ)
  simpa only [mul_assoc,integral_toReal_rnDeriv_mul hν] using h

theorem RowWeakStar.subseq (hw : RowWeakStar Λ pj p) {s : ℕ → ℕ} (hs : StrictMono s) :
    RowWeakStar Λ (fun j => pj (s j)) p :=
  fun ζ hζ => (hw ζ hζ).comp hs.tendsto_atTop

/-- Density sequence with an integrable limit absolutely continuous
with respect to the reference flux Λ. -/
structure FluxSequence (μ Λ : Measure α) (Fj : ℕ → α → ℝ) (F : α → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ F x
  measurable : Measurable F
  integrable : Integrable F μ
  each : ∀ j, Integrable (Fj j) μ
  limit : Tendsto (fun j => ∫ x, |Fj j x - F x| ∂μ) atTop (𝓝 0)
  ac : μ.withDensity (fun x => ENNReal.ofReal (F x)) ≪ Λ

theorem FluxSequence.subseq (hf : FluxSequence μ Λ Fj F)
    {s : ℕ → ℕ} (hs : StrictMono s) : FluxSequence μ Λ (fun j => Fj (s j)) F :=
  ⟨hf.nonneg,hf.measurable,hf.integrable,fun j => hf.each (s j),
   hf.limit.comp hs.tendsto_atTop,hf.ac⟩

/-- A bounded changing multiplier; in applications this is a shifted
CDF times a spatial difference quotient and a time indicator. -/
structure MovingTest (μ : Measure α) (Bj : ℕ → α → ℝ) (B : α → ℝ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  measurable : Measurable B
  each : ∀ j, Measurable (Bj j)
  bound : ∀ x, ‖B x‖ ≤ L
  bound_j : ∀ j x, ‖Bj j x‖ ≤ L
  ae_limit : ∀ᵐ x ∂μ, Tendsto (fun j => Bj j x) atTop (𝓝 (B x))

variable {L : ℝ}

theorem MovingTest.subseq (hb : MovingTest μ Bj B L)
    {s : ℕ → ℕ} (hs : StrictMono s) : MovingTest μ (fun j => Bj (s j)) B L :=
  ⟨hb.nonneg,hb.measurable,fun j => hb.each (s j),hb.bound,fun j => hb.bound_j (s j),
   hb.ae_limit.mono fun _ h => h.comp hs.tendsto_atTop⟩

theorem MovingTest.oscillation (hb : MovingTest μ Bj B L) (iF : Integrable F μ) :
    Tendsto (fun j => ∫ x, ‖F x‖ * ‖Bj j x - B x‖ ∂μ) atTop (𝓝 0) := by
  conv_rhs => rw [← show (∫ _x : α, (0:ℝ) ∂μ) = 0 by simp]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖F x‖ * (L+L))
  · intro j
    exact iF.norm.aestronglyMeasurable.mul
      (((hb.each j).sub hb.measurable).norm.aestronglyMeasurable)
  · exact iF.norm.mul_const _
  · intro j
    apply Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (hb.bound_j j x) (hb.bound x))) (norm_nonneg _)
  · filter_upwards [hb.ae_limit] with x hx
    simpa using ((hx.sub (tendsto_const_nhds (x := B x))).norm.const_mul ‖F x‖)

theorem MovingTest.error (hb : MovingTest μ Bj B L) (hf : FluxSequence μ Λ Fj F)
    (hp : ∀ j, UnitRow (pj j)) (j : ℕ) :
    ‖(∫ x, Fj j x * (Bj j x * pj j x) ∂μ) - (∫ x, F x * (B x * pj j x) ∂μ)‖ ≤
      L * (∫ x, |Fj j x - F x| ∂μ) + ∫ x, ‖F x‖ * ‖Bj j x - B x‖ ∂μ := by
  have norm_aux {w : α → ℝ} (hw : ∀ x, ‖w x‖ ≤ L) (x : α) :
      ‖w x * pj j x‖ ≤ L := by
    rw [norm_mul]
    exact (mul_le_mul (hw x) ((hp j).norm_le x) (norm_nonneg _) hb.nonneg).trans_eq (mul_one _)
  have ih := (hf.each j).mul_bdd ((hb.each j).mul (hp j).measurable).aestronglyMeasurable
    (Eventually.of_forall (norm_aux (hb.bound_j j)))
  have ii := hf.integrable.mul_bdd (hb.measurable.mul (hp j).measurable).aestronglyMeasurable
    (Eventually.of_forall (norm_aux hb.bound))
  have ha : Integrable (fun x => L * |Fj j x - F x|) μ :=
    ((hf.each j).sub hf.integrable).abs.const_mul L
  have hc : Integrable (fun x => ‖F x‖ * ‖Bj j x - B x‖) μ :=
    hf.integrable.norm.mul_bdd (((hb.each j).sub hb.measurable).norm.aestronglyMeasurable)
      (Eventually.of_forall (fun x => by
        rw [norm_norm]
        exact (norm_sub_le _ _).trans (add_le_add (hb.bound_j j x) (hb.bound x))))
  erw [← integral_sub ih ii,← integral_const_mul,← integral_add ha hc]
  apply norm_integral_le_of_norm_le (ha.add hc)
  apply Eventually.of_forall
  intro x
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [show Fj j x * (Bj j x * pj j x) - F x * (B x * pj j x) =
    (Bj j x * pj j x) * (Fj j x-F x) + (F x * (Bj j x-B x)) * pj j x by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul (Bj j x * pj j x),norm_mul (F x * (Bj j x - B x)),
    norm_mul (F x),Real.norm_eq_abs (Fj j x-F x)]
  apply add_le_add (mul_le_mul_of_nonneg_right (norm_aux (hb.bound_j j) x) (abs_nonneg _))
  exact (mul_le_mul_of_nonneg_left ((hp j).norm_le x)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (mul_one _)

/-- The three limits used for (8.3): take Fj=Fh, Hh or min(Qh Fh,QF).
In the last case the rows are rj·pj and the limit row is χ. -/
theorem flux_test_limit [IsFiniteMeasure Λ] (hf : FluxSequence μ Λ Fj F)
    (hb : MovingTest μ Bj B L) (hp : ∀ j, UnitRow (pj j)) (hw : RowWeakStar Λ pj p) :
    Tendsto (fun j => ∫ x, Fj j x * (Bj j x * pj j x) ∂μ) atTop
      (𝓝 (∫ x, F x * (B x * p x) ∂μ)) := by
  let M := μ.withDensity (fun x => ENNReal.ofReal (F x))
  let _ : IsFiniteMeasure M := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable (Eventually.of_forall hf.nonneg)]
    exact ENNReal.ofReal_ne_top)
  have iB : Integrable B M := Integrable.of_bound hb.measurable.aestronglyMeasurable L
    (Eventually.of_forall hb.bound)
  have h₀ := hw.rebase hf.ac B iB
  have rew (f : α → ℝ) : (∫ x, f x ∂M) = ∫ x, F x * f x ∂μ :=
    integral_flux rfl hf.measurable (Eventually.of_forall hf.nonneg) f
  change Tendsto (fun j => ∫ x, B x * pj j x ∂M) atTop (𝓝 (∫ x, B x * p x ∂M)) at h₀
  simp_rw [rew] at h₀
  have h₁ : Tendsto (fun j => L * (∫ x, |Fj j x - F x| ∂μ) +
      ∫ x, ‖F x‖ * ‖Bj j x - B x‖ ∂μ) atTop (𝓝 0) := by
    simpa using (hf.limit.const_mul L).add (hb.oscillation hf.integrable)
  exact h₀.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun j => by
    rw [dist_comm,dist_eq_norm]
    exact hb.error hf hp j) h₁)

end LSV.ProductMeasure
