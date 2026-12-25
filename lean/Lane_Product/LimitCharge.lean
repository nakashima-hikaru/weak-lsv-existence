module

public import Lane_Product.SpreadComparison

@[expose] public section

/-!
# Section 8. Transfer of coarse conditioning to the (possibly singular) occupation.

First take the conditional contraction on the bare occupation.  Only
after that step introduce the Radon--Nikodym factor dΛ/dπ. Its tail
is estimated using the §5 integrability, not a bound on that factor.
-/
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal unitInterval
namespace LSV.ProductMeasure
open BernsteinGrid Forward

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {D : α → ℝ} {r : α → ℝ} {rc : ℕ → α → ℝ}

theorem weighted_twoScale [IsFiniteMeasure μ] (hm : Measurable D)
    (hn : ∀ x, 0 ≤ D x) (hi : Integrable D μ)
    (hr : UnitRow r) (hc : ∀ n, UnitRow (rc n))
    (h : Tendsto (fun n => ∫ x, |rc n x - r x| ∂μ) atTop (𝓝 0)) :
    TwoScale (weighted μ D) (fun _ => r) (fun n _ => rc n) := by
  intro ε he
  obtain ⟨K,hK,hcut⟩ := testTail_small hi (show 0 < ε/2 by positivity)
  have ht : (∫ x, if 2*K < D x then D x else 0 ∂μ) ≤
      3 * (∫ x, testTail D K x ∂μ) := by
    rw [← integral_const_mul]
    have ht' : Integrable (testTail D K) μ :=
      (hi.sub (integrable_const K)).sup (integrable_const (0:ℝ))
    apply integral_mono (hi.indicator (measurableSet_lt measurable_const hm)) (ht'.const_mul _)
    intro x
    change (if 2*K < D x then D x else 0) ≤ 3 * max (D x - K) 0
    split
    · rename_i hx
      linarith [le_max_left (D x-K) 0]
    · exact mul_nonneg (by norm_num) (le_max_right _ _)
  have hk : 0 < 2*K := by positivity
  filter_upwards [h.eventually (gt_mem_nhds (show 0 < ε/2/(2*K) by positivity))] with n hδ
  apply Eventually.of_forall
  intro j
  rw [integral_flux (Λ := weighted μ D) (μ := μ) (H := D) rfl hm (Eventually.of_forall hn)]
  have h₁ := charge_transfer (MeasurePreserving.id μ) hi hm (hc n) hr hk
  simp only [id_eq] at h₁
  simp only [abs_sub_comm (r _) (rc n _)]
  have h₂ := (lt_div_iff₀ hk).mp hδ
  linarith only [h₁,h₂,hcut,ht]

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] {f f' : ℝ × Z → ℝ} {fc : ℕ → ℝ × Z → ℝ}
  {V : ProbabilityMeasure (SkorokhodD01 × Z)} {Q : ProbabilityMeasure Z}
  {time : ℝ → I} {T : ℝ} {q : Measure Point} {R R' : Point → ℝ}
  {Rc : ℕ → Point → ℝ}

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem timeBase_preserving (T : ℝ) (h : V.map Prod.snd = Q) :
    MeasurePreserving timeBase (jointTime T V) ((timeVol T).prod (Q : Measure Z)) := by
  have hp : MeasurePreserving Prod.snd (V : Measure (SkorokhodD01 × Z)) (Q : Measure Z) :=
    ⟨measurable_snd,congrArg ProbabilityMeasure.toMeasure h⟩
  exact (MeasurePreserving.id (timeVol T)).prod hp

def priceAverager (Z : Type*) [MeasurableSpace Z] (ht : Measurable time) :
    Averager Point (ℝ × SkorokhodD01 × Z) where
  apply g := g ∘ timePrice time
  preserve _ h := ⟨h.measurable.comp (timePrice_meas ht),fun _ => h.bound _⟩

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem Projected.represents (h : Projected T time V q f R) (ht : Measurable time)
    (hf : UnitRow f) (hr : UnitRow R) :
    RepresentsRow q (jointTime T V) (priceAverager Z ht) (fun _ => 1) (fun _ => 1)
      (f ∘ timeBase) R := by
  intro g hg
  have he := integral_flux (Λ := weighted q R) (μ := q) (H := R) rfl
    hr.measurable (Eventually.of_forall fun x => (hr.bound x).1) g
  have hz := hf.comp (timeBase_meas (Z := Z))
  rw [h,integral_map (timePrice_meas ht).aemeasurable hg.measurable.aestronglyMeasurable,
    integral_flux (Λ := weighted (jointTime T V) (f ∘ timeBase)) (μ := jointTime T V) (H := f ∘ timeBase) rfl hz.measurable
      (Eventually.of_forall fun x => (hz.bound x).1)] at he
  simpa only [one_mul,mul_one,priceAverager,Function.comp_apply,mul_comm] using he.symm

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem Projected.bound [IsFiniteMeasure q] (h : Projected T time V q f R)
    (h' : Projected T time V q f' R') (ht : Measurable time) (hb : V.map Prod.snd = Q)
    (hf : UnitRow f) (hf' : UnitRow f') (hr : UnitRow R) (hr' : UnitRow R') :
    (∫ x, |R x - R' x| ∂q) ≤ ∫ y, |f y - f' y| ∂(timeVol T).prod (Q : Measure Z) := by
  have hp := timeBase_preserving T hb
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable
    (hf.abs_sub hf').measurable.aestronglyMeasurable]
  simpa only [one_mul,Function.comp_apply] using row_contraction hr hr'
    (hf.comp hp.measurable) (hf'.comp hp.measurable) (integrable_const (1:ℝ))
    (integrable_const (1:ℝ)) (Eventually.of_forall fun _ => zero_le_one)
    (h.represents ht hf hr) (h'.represents ht hf' hr')

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem Projected.twoScale [IsFiniteMeasure q] {w : Point → ℝ}
    (hm : Measurable w) (hn : ∀ x, 0 ≤ w x) (hi : Integrable w q)
    (h : Projected T time V q f R) (hc : ∀ n, Projected T time V q (fc n) (Rc n))
    (ht : Measurable time) (hb : V.map Prod.snd = Q)
    (hf : UnitRow f) (hfc : ∀ n, UnitRow (fc n)) (hr : UnitRow R)
    (hrc : ∀ n, UnitRow (Rc n))
    (hL : Tendsto (fun n => ∫ x, |fc n x - f x| ∂(timeVol T).prod (Q : Measure Z))
      atTop (𝓝 0)) :
    TwoScale (Spread.law q w) (fun _ => R) (fun n _ => Rc n) := by
  apply weighted_twoScale (gridRate_meas hm hCoeff) (gridRate_nn hn hCoeff_nonneg)
      (gridRate_int hi hCoeff) hr hrc
  exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun n => (hc n).bound h ht hb (hfc n) hf (hrc n) hr) hL

end LSV.ProductMeasure
