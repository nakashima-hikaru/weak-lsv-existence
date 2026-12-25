/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
The auxiliary rigidity argument. Any compact Young row with the constraints in (4.1)
is Dirac. Moments here are nonnegative extended integrals; finiteness
is a conclusion, not an extra input.
-/
module

public import Lane_Rigidity.DenseRows

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal ProbabilityTheory Topology BoundedContinuousFunction

namespace LSV.Young
open Rigidity
variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  [CompactSpace A] [PolishSpace A] {ν : Measure (Triple A)} [IsProbabilityMeasure ν]
  {r q : ProbabilityMeasure A} {a : C(A,ℝ)}

local instance : BorelSpace (ProbabilityMeasure A) := law_borel
local instance : PolishSpace (ProbabilityMeasure A) := law_polish

theorem ext_unit {μ μ' : Measure A} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (h : ∀ f : UnitTest A, (∫ x, f.1 x ∂μ) = ∫ x, f.1 x ∂μ') : μ = μ' := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let b := ‖f‖ + 1
  have hb : 0 < b := by unfold b; positivity
  let g : C(A,ℝ) := ⟨fun x => (f x+b)/(2*b),
    (f.continuous.add continuous_const).div_const _⟩
  have hg (x : A) : 0 ≤ g x ∧ g x ≤ 1 := by
    have hx : |f x| ≤ b := by
      rw [← Real.norm_eq_abs]
      exact (f.norm_coe_le_norm x).trans (le_add_of_nonneg_right zero_le_one)
    obtain ⟨hlo,hhi⟩ := abs_le.mp hx
    have hpos : 0 < 2*b := by positivity
    exact ⟨div_nonneg (by linarith) hpos.le,(div_le_iff₀ hpos).mpr (by linarith)⟩
  have he := h ⟨g,hg⟩
  change (∫ x, (f x+b)/(2*b) ∂μ) = ∫ x, (f x+b)/(2*b) ∂μ' at he
  rw [integral_div, integral_div, integral_add (continuous_int _ f.continuous)
    (integrable_const b),integral_add (continuous_int _ f.continuous) (integrable_const b),
    integral_const,integral_const,probReal_univ,probReal_univ] at he
  exact add_right_cancel ((div_left_inj₀ (by positivity : 2*b ≠ 0)).mp he)

theorem Row.first (h : Row ν r q a) : P ∘ₘ ν = (r : Measure A) := by
  apply ext_unit
  intro f
  rw [(mean_integral (P := P) (μ := ν) (continuous_int _ f.1.continuous)).2]
  exact h.left f

theorem Row.second (h : Row ν r q a) : Q ∘ₘ ν = (q : Measure A) := by
  apply ext_unit
  intro f
  rw [(mean_integral (P := Q) (μ := ν) (continuous_int _ f.1.continuous)).2]
  exact h.right f

omit [CompactSpace A] in
theorem square_sym (p q : Measure A) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (f : A → ℝ) (hf : Continuous f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (∫ z, squareTest f z ∂symPair p q) = 2 * ((∫ x, f x ∂p) * ∫ x, f x ∂q) := by
  rw [symPair_integral p q (square_integrable _ hf.measurable
    (fun x => unit_abs (hb x))) (fun z => mul_comm _ _)]
  unfold squareTest
  rw [integral_prod_mul]

theorem Row.psd (h : Row ν r q a) (f : A → ℝ) (hf : Measurable f)
    (hb : ∃ C, ∀ x, |f x| ≤ C) :
    (∫ z, f z.1 * f z.2 ∂(pairKernel P Q ∘ₘ ν)) ≤
      ∫ z, f z.1 * f z.2 ∂symPair (P ∘ₘ ν) (Q ∘ₘ ν) := by
  refine defect_borel (mean_pair_fst ν P Q) (mean_pair_snd ν P Q)
    (symPair_fst _ _) (symPair_snd _ _) ?_ f hf hb
  intro g hg hg'
  rw [h.first,h.second,square_sym _ _ g hg hg',
    (mean_integral (μ := ν) (P := pairKernel P Q) (square_integrable _ hg.measurable
      (fun x => unit_abs (hg' x)))).2]
  simp_rw [pairKernel_apply,square_sym _ _ g hg hg']
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h.joint ⟨⟨g,hg⟩,hg'⟩) (by norm_num)

/-- Push the absence of endpoint mass to each coordinate of the Young row. -/
theorem Row.interior (h : Row ν r q a) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1)
    (hr : ∀ᵐ x ∂(r : Measure A), 0 < a x ∧ a x < 1)
    (hq : ∀ᵐ x ∂(q : Measure A), 0 < a x ∧ a x < 1) :
    ∀ᵐ z ∂ν, (0 < theta z ∧ theta z < 1) ∧
      (P z).withDensity (density (undoLevel ∘ a)) = ENNReal.ofReal (meanLevel z) • Q z := by
  rw [← h.first] at hr
  rw [← h.second] at hq
  filter_upwards [Measure.ae_ae_of_ae_comp hr,Measure.ae_ae_of_ae_comp hq,h.exactRow]
    with z hz hz' hz''
  refine recover_levels (P z) (Q z) a a.continuous.measurable ha hz hz' (theta z) ?_
  intro f hf
  exact sub_eq_zero.mp (hz'' ⟨f,hf⟩)

def clipLevel (m : ℝ) : I := ⟨level (max m 0),by
  rcases (le_max_right m 0).eq_or_lt with h|h
  · rw [← h]; simp [level]
  · exact ⟨(level_mem h).1.le,(level_mem h).2.le⟩⟩

theorem clipLevel_val {m : ℝ} (hm : 0 < m) : (clipLevel m).val = level m := by
  simp [clipLevel,max_eq_left hm.le]

theorem clipLevel_measurable : Measurable clipLevel := by
  unfold clipLevel
  have h := measurable_id.max (measurable_const (a := (0:ℝ)))
  exact (h.div (measurable_const.add h)).subtype_mk

def moment (a : C(A,ℝ)) (r : ProbabilityMeasure A) : ℝ≥0∞ :=
  ∫⁻ x, density (undoLevel ∘ a) x ∂(r : Measure A)

def centre (a : C(A,ℝ)) (r q : ProbabilityMeasure A) : Triple A :=
  (r,q,clipLevel (moment a r).toReal)

def ValidRow (a : C(A,ℝ)) (r q : ProbabilityMeasure A) : Prop :=
  (0 < moment a r ∧ moment a r < ⊤) ∧
    (r : Measure A).withDensity (density (undoLevel ∘ a)) = moment a r • (q : Measure A)

theorem Row.dirac (h : Row ν r q a) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1)
    (hr : ∀ᵐ x ∂(r : Measure A), 0 < a x ∧ a x < 1)
    (hq : ∀ᵐ x ∂(q : Measure A), 0 < a x ∧ a x < 1) :
    ValidRow a r q ∧ ν = Measure.dirac (centre a r q) := by
  have hi := h.interior ha hr hq
  have hb : ExactBias ν P Q (undoLevel ∘ a) meanLevel := by
    filter_upwards [hi] with z hz
    exact ⟨div_pos hz.1.1 (sub_pos.mpr hz.1.2),hz.2⟩
  obtain ⟨m,hm,he,hd,hc⟩ := collapse hb (fun _ => undoLevel_pos _)
    (undoLevel_measurable.comp a.continuous.measurable) h.psd
  rw [h.first] at he
  rw [h.first,h.second] at hd hc
  change moment a r = ENNReal.ofReal m at he
  refine ⟨?_,?_⟩
  · unfold ValidRow
    rw [he]
    exact ⟨⟨ENNReal.ofReal_pos.mpr hm,ENNReal.ofReal_lt_top⟩,hd⟩
  · have heq : id =ᵐ[ν] (fun _ => centre a r q) := by
      filter_upwards [hc,hi] with z hz hz'
      refine Prod.ext (Subtype.ext hz.1) (Prod.ext (Subtype.ext hz.2.1) (Subtype.ext ?_))
      change theta z = (clipLevel (moment a r).toReal).val
      rw [he,ENNReal.toReal_ofReal hm.le,clipLevel_val hm,level]
      have hθ : theta z = m * (1-theta z) :=
        (div_eq_iff (sub_pos.mpr hz'.1.2).ne').mp hz.2.2
      apply (eq_div_iff (by linarith : 1+m ≠ 0)).mpr
      linarith
    simpa only [Measure.map_id,Measure.map_const,measure_univ,one_smul]
      using Measure.map_congr heq

end LSV.Young
