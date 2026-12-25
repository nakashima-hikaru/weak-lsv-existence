module

public import Lane_RateUI.Reference

@[expose] public section

/-! Projection to a finite node at fixed time.  The time test and
integrability of the projected variable follow from the finite row formula;
no lower bound on any of the node masses is needed. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.BernsteinGrid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {κ : Type*} [Fintype κ]

lemma slices {p : Ω × ℝ → Prop} (hp : ∀ᵐ z ∂P.prod dt₁, p z) :
    ∀ᵐ t ∂dt₁, ∀ᵐ ω ∂P, p (ω,t) :=
  Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp)

def projection (P : Measure Ω) (K : Ω × ℝ → κ) (F : Ω × ℝ → ℝ)
    (G : ℝ → κ → ℝ) : Prop :=
  ∀ᵐ t ∂dt₁, ∀ φ : κ → ℝ,
    (∫ ω, φ (K (ω,t)) * F (ω,t) ∂P) =
    ∫ ω, φ (K (ω,t)) * G t (K (ω,t)) ∂P

variable {K : Ω × ℝ → κ} {F : Ω × ℝ → ℝ} {G : ℝ → κ → ℝ}

lemma projected_int (hs : projection P K F G) (hi : Integrable F (P.prod dt₁))
    (hg : Measurable (fun p => G p.2 (K p)))
    (hn : ∀ᵐ p ∂P.prod dt₁, 0 ≤ G p.2 (K p)) :
    Integrable (fun p => G p.2 (K p)) (P.prod dt₁) := by
  refine (integrable_prod_iff' hg.aestronglyMeasurable).2 ⟨?_,?_⟩
  · refine Eventually.of_forall fun t => ?_
    obtain ⟨C,hC⟩ := Finite.exists_le (fun k => ‖G t k‖)
    exact (integrable_const C).mono'
      ((hg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (Eventually.of_forall (fun ω => hC (K (ω,t))))
  · apply hi.integral_prod_right.congr
    filter_upwards [hs,slices hn] with t ht ht'
    have h := ht (fun _ => 1)
    simp only [one_mul] at h
    refine h.trans (integral_congr_ae ?_)
    filter_upwards [ht'] with ω hω
    exact (Real.norm_of_nonneg hω).symm

omit [Fintype κ] in
lemma projected_test (hs : projection P K F G) (hi : Integrable F (P.prod dt₁))
    (hg : Integrable (fun p => G p.2 (K p)) (P.prod dt₁))
    (e : ℝ → κ → Prop) (he : MeasurableSet {p | e p.2 (K p)}) :
    (∫ p, {z | e z.2 (K z)}.indicator F p ∂P.prod dt₁) =
    ∫ p, {z | e z.2 (K z)}.indicator (fun z => G z.2 (K z)) p ∂P.prod dt₁ := by
  classical
  rw [integral_prod_symm _ (hi.indicator he),integral_prod_symm _ (hg.indicator he)]
  apply integral_congr_ae
  filter_upwards [hs] with t ht
  have h := ht (fun k => if e t k then 1 else 0)
  simpa only [indicator_apply,mem_ofPred_eq,ite_mul,one_mul,zero_mul] using h

variable [MeasurableSpace κ] [MeasurableSingletonClass κ]

lemma table_meas {G : ℝ → κ → ℝ} (h : ∀ k, Measurable (fun t => G t k))
    (hk : Measurable K) : Measurable (fun p => G p.2 (K p)) :=
  (measurable_from_prod_countable_left
    (f:=fun z : ℝ × κ => G z.1 z.2) h).comp (measurable_snd.prodMk hk)

lemma atom_sum {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {J : E → κ} (hJ : Measurable J) (f : κ → ℝ) :
    (∫ ω, f (J ω) ∂μ) = ∑ k, μ.real {ω | J ω = k} * f k := by
  classical
  let T : κ → E → ℝ := fun k => {ω | J ω = k}.indicator (fun _ => f k)
  have hm (k : κ) : MeasurableSet {ω | J ω = k} := hJ (measurableSet_singleton k)
  have hi (k : κ) : Integrable (T k) μ := (integrable_const _).indicator (hm k)
  have he : (fun ω => f (J ω)) = fun ω => ∑ k, T k ω := by
    funext ω
    simp [T, indicator_apply]
  rw [he,integral_finsetSum _ (fun k _ => hi k)]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [T]
  rw [integral_indicator (hm k),setIntegral_const,smul_eq_mul]

end LSV.RateControl
