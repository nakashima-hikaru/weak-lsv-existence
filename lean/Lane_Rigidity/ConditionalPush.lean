/-
Conditional expectations as equality of two weighted laws.
The source measure may live on any measurable space. In particular
we never need a density for the price occupation.
-/
module

public import Lane_Rigidity.TerminalRow

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.GridKernel
open Young BernsteinGrid

variable {E : Type*} [MeasurableSpace E] {P : Measure E}
    {q : Measure ST} [IsFiniteMeasure q]
    {X : E → ST} {Y : E → V} {r : Kernel ST V} [IsMarkovKernel r] {f : V → ℝ}

theorem weighted_push (hX : Measurable X) (hY : Measurable Y)
    (h : P.map (fun z => (X z,Y z)) = q ⊗ₘ r)
    (hf : Measurable f) (hb : ∀ v, f v ∈ Icc (0:ℝ) 1) :
    weighted q (kernelTest r f) = (weighted P (f ∘ Y)).map X := by
  have hi (x : ST) : Integrable f (r x) :=
    (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (hb v).1]; exact (hb v).2)
  have he (x : ST) :
      ENNReal.ofReal (kernelTest r f x) = ∫⁻ y, ENNReal.ofReal (f y) ∂r x :=
    ofReal_integral_eq_lintegral_ofReal (hi x) (Eventually.of_forall fun y => (hb y).1)
  ext s hs
  rw [weighted,Measure.map_apply hX hs,withDensity_apply _ hs,
    weighted,withDensity_apply _ (hX hs),←lintegral_indicator hs,
    ←lintegral_indicator (hX hs)]
  let F (x : ST × V) := s.indicator (fun _ => ENNReal.ofReal (f x.2)) x.1
  have hF : Measurable F := (hf.ennreal_ofReal.comp measurable_snd).indicator
    (measurable_fst hs)
  have h₀ : (∫⁻ z, F z ∂q ⊗ₘ r) = ∫⁻ z, F (X z,Y z) ∂P := by
    rw [← h,lintegral_map hF (hX.prodMk hY)]
  refine Eq.trans ?_ (h₀.trans ?_)
  · rw [Measure.lintegral_compProd hF]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ s
    · simp only [indicator_of_mem hx,he,F]
    · simp only [indicator_of_notMem hx,F,lintegral_zero]
  · apply lintegral_congr
    intro x
    classical
    simp only [F,Set.indicator_apply,Function.comp_apply,mem_preimage]

end LSV.GridKernel
