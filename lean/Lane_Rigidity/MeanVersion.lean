/-
Section 8, immediately following (meanlimit).
The occupation q is not replaced by its absolutely continuous part.
The version outside the active set is positive everywhere; no
unweighted convergence of the conditional means is used.
-/
module

public import Lane_Rigidity.BandRigidity

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Young

variable {X : Type*} [MeasurableSpace X]
  {q μ : Measure X} {α : X → ℝ} {R PiLim : Kernel X V}

def meanVersion (α : X → ℝ) (R : Kernel X V) (x : X) : ℝ :=
  if 0 < α x ∧ 0 < firstMoment R x ∧ firstMoment R x < ⊤
  then (firstMoment R x).toReal else 1

theorem meanVersion_measurable (hα : Measurable α) (R : Kernel X V) :
    Measurable (meanVersion α R) := by
  unfold meanVersion
  exact Measurable.ite ((measurableSet_lt (measurable_const (a := (0 : ℝ))) hα).inter (biasDomain_measurable R))
    (firstMoment_measurable R).ennreal_toReal measurable_const

theorem meanVersion_pos (α : X → ℝ) (R : Kernel X V) (x : X) :
    0 < meanVersion α R x := by
  unfold meanVersion
  split_ifs with h
  · exact ENNReal.toReal_pos h.2.1.ne' h.2.2.ne
  · exact one_pos

theorem meanVersion_on {x : X}
    (ha : 0 < α x) (hm : 0 < firstMoment R x ∧ firstMoment R x < ⊤) :
    meanVersion α R x = (firstMoment R x).toReal := ite_eq_left ⟨ha,hm⟩

theorem meanVersion_off {x : X}
    (h : α x = 0 ∨ ¬ (0 < firstMoment R x ∧ firstMoment R x < ⊤)) :
    meanVersion α R x = 1 := by
  apply ite_eq_right
  exact fun ht => h.elim ht.1.ne' (fun hn => hn ht.2)

theorem active_ae (hα : Measurable α) (hμ : μ = q.withDensity (fun x => ENNReal.ofReal (α x)))
    {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂q, 0 < α x → p x := by
  rw [hμ, ae_withDensity_iff hα.ennreal_ofReal] at hp
  exact hp.mono fun _ h ha => h (ENNReal.ofReal_pos.mpr ha).ne'

theorem flux_positive (hα : Measurable α)
    (hμ : μ = q.withDensity (fun x => ENNReal.ofReal (α x))) :
    ∀ᵐ x ∂μ, 0 < α x := by
  rw [hμ, ae_withDensity_iff hα.ennreal_ofReal]
  exact Eventually.of_forall fun _ ha => ENNReal.ofReal_pos.mp (pos_of_ne_zero ha)

theorem meanVersion_ae (hα : Measurable α)
    (hμ : μ = q.withDensity (fun x => ENNReal.ofReal (α x)))
    (hm : ∀ᵐ x ∂μ, 0 < firstMoment R x ∧ firstMoment R x < ⊤) :
    (fun x => (firstMoment R x).toReal) =ᵐ[μ] meanVersion α R := by
  filter_upwards [flux_positive hα hμ, hm] with x ha hx
  exact (meanVersion_on ha hx).symm

theorem meanVersion_limit (hα : Measurable α)
    (hμ : μ = q.withDensity (fun x => ENNReal.ofReal (α x)))
    (hm : ∀ᵐ x ∂μ, 0 < firstMoment R x ∧ firstMoment R x < ⊤)
    {m : ℕ → X → ℝ}
    (ht : TendstoInMeasure μ m atTop (fun x => (firstMoment R x).toReal)) :
    TendstoInMeasure μ m atTop (meanVersion α R) :=
  ht.congr_right (meanVersion_ae hα hμ hm)

/-- The limiting drift as a Borel function of time--state and the
strictly positive factor value. -/
def rowRate (α : X → ℝ) (R : Kernel X V) (xv : X × V) : ℝ :=
  α xv.1 * xv.2.val / meanVersion α R xv.1

theorem rowRate_measurable (hα : Measurable α) (R : Kernel X V) :
    Measurable (rowRate α R) :=
  ((hα.comp measurable_fst).mul (measurable_subtype_coe.comp measurable_snd)).div
    ((meanVersion_measurable hα R).comp measurable_fst)

theorem rowRate_nonneg (h₀ : ∀ x, 0 ≤ α x) (R : Kernel X V) (xv : X × V) :
    0 ≤ rowRate α R xv :=
  div_nonneg (mul_nonneg (h₀ _) xv.2.property.le) (meanVersion_pos _ _ _).le

/-- On each row, the unnormalised drift measure is α times the
actual limiting size-biased row, even when α vanishes. -/
theorem rowRate_section {x : X} (h₀ : 0 ≤ α x)
    (hp : 0 < α x → (0 < firstMoment R x ∧ firstMoment R x < ⊤) ∧
      ∀ A : Set V, MeasurableSet A →
        PiLim x A = (∫⁻ v in A, ENNReal.ofReal v.val ∂R x) / firstMoment R x)
    {A : Set V} (hA : MeasurableSet A) :
    (∫⁻ v in A, ENNReal.ofReal (rowRate α R (x,v)) ∂R x) =
      ENNReal.ofReal (α x) * PiLim x A := by
  rcases h₀.eq_or_lt with h | h
  · simp [rowRate, ← h]
  rcases hp h with ⟨hm,hp⟩
  have he (v : V) : ENNReal.ofReal (rowRate α R (x,v)) =
      (ENNReal.ofReal (α x) * (firstMoment R x)⁻¹) * ENNReal.ofReal v.val := by
    change ENNReal.ofReal (α x * v.val / meanVersion α R x) = _
    rw [ENNReal.ofReal_div_of_pos (meanVersion_pos _ _ _), ENNReal.ofReal_mul h.le,
      meanVersion_on h hm, ENNReal.ofReal_toReal hm.2.ne, ENNReal.div_eq_inv_mul]
    ac_rfl
  simp only [he]
  rw [lintegral_const_mul _ measurable_subtype_coe.ennreal_ofReal, hp A hA,
    ENNReal.div_eq_inv_mul, mul_assoc]

variable [IsFiniteMeasure q] [IsFiniteMeasure μ] [IsMarkovKernel R] [IsMarkovKernel PiLim]

/-- Weighted law of (time--state, factor value). This implies the
normalization of the drift and identifies the entire weighted joint
law, not just its total mass. -/
theorem rowRate_joint (hα : Measurable α) (h₀ : ∀ x, 0 ≤ α x)
    (hμ : μ = q.withDensity (fun x => ENNReal.ofReal (α x)))
    (hp : ∀ᵐ x ∂μ, (0 < firstMoment R x ∧ firstMoment R x < ⊤) ∧
      ∀ A : Set V, MeasurableSet A →
        PiLim x A = (∫⁻ v in A, ENNReal.ofReal v.val ∂R x) / firstMoment R x) :
    (q ⊗ₘ R).withDensity (fun p => ENNReal.ofReal (rowRate α R p)) = μ ⊗ₘ PiLim := by
  ext s hs
  have hd := (rowRate_measurable hα R).ennreal_ofReal
  rw [withDensity_apply _ hs, ← lintegral_indicator hs,
    Measure.lintegral_compProd (hd.indicator hs), Measure.compProd_apply hs, hμ,
    lintegral_withDensity_eq_lintegral_mul q hα.ennreal_ofReal
      (Kernel.measurable_kernel_prodMk_left hs)]
  apply lintegral_congr_ae
  filter_upwards [active_ae hα hμ hp] with x hx
  have hs' := hs.preimage (measurable_prodMk_left (x := x))
  simp only [← indicator_comp_right (Prod.mk x), lintegral_indicator hs', Pi.mul_apply]
  exact rowRate_section (h₀ x) hx hs'

end LSV.Young
