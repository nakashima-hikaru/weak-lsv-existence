/-
Section 8, (meanlimit).  A type-correct connection from §4 to the
limiting coefficient on an arbitrary source with the prescribed
time--state and factor occupation law.
-/
module

public import Lane_Rigidity.MeanVersion

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Young

variable {X : Type*} [MeasurableSpace X]
  {q μ : Measure X} [IsFiniteMeasure q] [IsFiniteMeasure μ]
  {α : X → ℝ} {R PiLim : Kernel X V} [IsMarkovKernel R] [IsMarkovKernel PiLim]

omit [IsFiniteMeasure q] [IsMarkovKernel R] in
theorem rowRate_mass (hα : Measurable α) (h₀ : ∀ x, 0 ≤ α x)
    (hj : (q ⊗ₘ R).withDensity (fun p => ENNReal.ofReal (rowRate α R p)) = μ ⊗ₘ PiLim) :
    Integrable (rowRate α R) (q ⊗ₘ R) ∧
    (∫ p, rowRate α R p ∂q ⊗ₘ R) = (μ univ).toReal := by
  have hn : 0 ≤ᵐ[q ⊗ₘ R] rowRate α R :=
    Eventually.of_forall (rowRate_nonneg h₀ R)
  have hd := (rowRate_measurable hα R).aestronglyMeasurable (μ := q ⊗ₘ R)
  have hi : (∫⁻ p, ENNReal.ofReal (rowRate α R p) ∂q ⊗ₘ R) = μ univ := by
    have ht := congrArg (fun ν : Measure (X × V) => ν univ) hj
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      Measure.compProd_apply_univ] using ht
  refine ⟨⟨hd, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩,?_⟩
  · rw [hi]
    exact measure_lt_top _ _
  · rw [integral_eq_lintegral_of_nonneg_ae hn hd, hi]

omit [IsFiniteMeasure q] [IsMarkovKernel R] in
/-- The source may be completed. Only the specified joint occupation
law enters; no independence between the two coordinates is imposed. -/
theorem rowRate_realization {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → X} {v : Ω → V}
    (hα : Measurable α) (h₀ : ∀ x, 0 ≤ α x)
    (hj : (q ⊗ₘ R).withDensity (fun p => ENNReal.ofReal (rowRate α R p)) = μ ⊗ₘ PiLim)
    (hU : Measurable U) (hv : Measurable v)
    (hP : P.map (fun w => (U w,v w)) = q ⊗ₘ R) :
    Integrable (fun w => α (U w) * (v w).val / meanVersion α R (U w)) P ∧
      (∫ w, α (U w) * (v w).val / meanVersion α R (U w) ∂P) = (μ univ).toReal := by
  obtain ⟨hd,he⟩ := rowRate_mass hα h₀ hj
  rw [← hP] at hd he
  rw [integral_map (hU.prodMk hv).aemeasurable (rowRate_measurable hα R).aestronglyMeasurable] at he
  exact ⟨hd.comp_measurable (hU.prodMk hv),he⟩

/-- Final form from (pair) to (meanlimit), with a positive Borel
version, the raw bias formula on the active q-part, and the limiting
coefficient law. -/
theorem meanlimit
    {Rj : ℕ → Kernel X V} [∀ j, IsMarkovKernel (Rj j)]
    (hα : Measurable α) (h₀ : ∀ x, 0 ≤ α x)
    (hμ : μ = q.withDensity (fun x => ENNReal.ofReal (α x)))
    (hm : ∀ j, ∀ᵐ x ∂μ, 0 < firstMoment (Rj j) x ∧ firstMoment (Rj j) x < ⊤)
    (hr : ∀ f : V → ℝ, Continuous f → (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
      WeakStar μ (fun j => kernelTest (Rj j) f) (kernelTest R f))
    (hp : ∀ f : V → ℝ, Continuous f → (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
      WeakStar μ (fun j => kernelTest (biasKernel (Rj j)) f) (kernelTest PiLim f))
    (hu : ∀ f : V → ℝ, Continuous f → (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
      ∀ ζ : X → ℝ, Integrable ζ μ → (∀ᵐ x ∂μ, 0 ≤ ζ x) →
        limsup (fun j => ∫ x, ζ x * (kernelTest (Rj j) f x *
          kernelTest (biasKernel (Rj j)) f x) ∂μ) atTop ≤
          ∫ x, ζ x * (kernelTest R f x * kernelTest PiLim f x) ∂μ) :
    Measurable (meanVersion α R) ∧ (∀ x, 0 < meanVersion α R x) ∧
    (∀ᵐ x ∂q, 0 < α x → (0 < firstMoment R x ∧ firstMoment R x < ⊤) ∧
      ∀ A : Set V, MeasurableSet A →
        PiLim x A = (∫⁻ v in A, ENNReal.ofReal v.val ∂R x) / firstMoment R x) ∧
    TendstoInMeasure μ (fun j x => (firstMoment (Rj j) x).toReal) atTop (meanVersion α R) ∧
    (q ⊗ₘ R).withDensity (fun p => ENNReal.ofReal (rowRate α R p)) = μ ⊗ₘ PiLim ∧
    Integrable (rowRate α R) (q ⊗ₘ R) ∧
    (∫ p, rowRate α R p ∂q ⊗ₘ R) = (μ univ).toReal := by
  obtain ⟨hs,ht⟩ := kernel_rigidity_4_1_geometric hm hr hp hu
  have hj := rowRate_joint hα h₀ hμ hs
  exact ⟨meanVersion_measurable hα R,meanVersion_pos _ _,active_ae hα hμ hs,
    meanVersion_limit hα hμ (hs.mono (fun _ hx => hx.1)) ht,hj,rowRate_mass hα h₀ hj⟩

end LSV.Young
