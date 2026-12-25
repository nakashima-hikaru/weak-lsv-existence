/-
§8. Support and vanishing mesh term from the actual reference
identities. In particular neither is an extra assumption on the limit.
-/
module

public import Lane_Rigidity.ApproxInputs

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology BoundedContinuousFunction unitInterval

namespace LSV.RateApprox
open RateControl Young BernsteinGrid RigidityGrid GridStop

variable {Z : Type*} [MeasurableSpace Z]
  {Q : Measure Z}
  {R : Reference} {S : Steps Q} {δ K e : ℝ}
  {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
  {p : (j : ℕ) → Measure (Ω j)} [∀ j, IsProbabilityMeasure (p j)]
  {B : (j : ℕ) → Ω j → Z} {u d : (j : ℕ) → Ω j × ℝ → ℝ}
  {g : ST → ℝ}
  {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
  {b : E → Z} {U D : E × ℝ → ℝ}

theorem rows_support {n : ℕ} {A : E × ℝ → ℝ} (hn : 0 < n)
    (hr : R.Rows P n U A) (hm : Measurable U) :
    ∀ᵐ w ∂P.prod dt₁, U w ∈ Icc (0:ℝ) 1 := by
  classical
  let M := U ⁻¹' (Icc (0:ℝ) 1)ᶜ
  let f : E × ℝ → ℝ := M.indicator (fun _ => (1:ℝ))
  have hi : Integrable f (P.prod dt₁) :=
    (integrable_const _).indicator (hm measurableSet_Icc.compl)
  have hn' : 0 ≤ f := fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hz : (∫ w, f w ∂P.prod dt₁) = 0 := by
    rw [integral_prod_symm _ hi]
    refine Eq.trans (integral_congr_ae (g := fun _ => (0:ℝ)) ?_) (by simp)
    filter_upwards [hr] with t ht
    have hx := ht (fun s _ => if s ∈ Icc (0:ℝ) 1 then 0 else 1)
    have hu : (∫ ω, f (ω,t) ∂P) =
        ∫ ω, if U (ω,t) ∈ Icc (0:ℝ) 1 then (0:ℝ) else 1 ∂P := by
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => by simp only [f,M,Set.indicator_apply,mem_preimage,
        mem_compl_iff,ite_not]
    rw [hu,hx]
    apply Finset.sum_eq_zero
    intro k _
    simp only [ite_eq_left (site_bound hn k),mul_zero]
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn' hi).mp hz] with w hw
  by_contra h
  have hx : w ∈ M := h
  simp only [f,Set.indicator_of_mem hx, Pi.zero_apply,one_ne_zero] at hw

theorem Grid.support (G : Grid R S p B u d g) (j : ℕ) :
    ∀ᵐ w ∂(p j).prod dt₁, u j w ∈ Icc (0:ℝ) 1 :=
  rows_support (G.pos j) (G.rows j) (G.state j)

omit [IsProbabilityMeasure P] in
theorem Terminal.support (F : Terminal R S P b U D g) :
    ∀ᵐ w ∂P.prod dt₁, U w ∈ Icc (0:ℝ) 1 := by
  have h : ∀ᵐ z ∂R.law, z.2 ∈ Icc (0:ℝ) 1 :=
    (occ_support R.hq R.support).mono fun _ h => Ioo_subset_Icc_self h
  rw [← F.price] at h
  exact ae_of_ae_map (measurable_snd.prodMk F.state).aemeasurable h

theorem Grid.drift_mass (G : Grid R S p B u d g) (j : ℕ) :
    (∫ w, d j w ∂(p j).prod dt₁) = ∫ t, totalRate R.L t ∂dt₁ := by
  have h := G.means j
  refine Eq.trans ?_ (R.mean (G.pos j) (G.rows j) (G.active_int j))
  refine Eq.trans ?_ ((h.test_d 0).trans ?_)
  · apply integral_congr_ae
    filter_upwards [h.factor, G.dnn j] with w hw hn
    rw [Set.indicator_apply]
    split
    · rfl
    · next ht =>
      have hx : G.A j w / atState (u j) (G.m j) w ≤ 0 := le_of_not_gt ht
      exact le_antisymm (hw.le.trans (mul_nonpos_of_nonpos_of_nonneg hx
        (step_pos S j (B j) w).le)) hn
  · apply integral_congr_ae
    filter_upwards [h.factor,h.positive_m,G.dnn j] with w hw hm hn
    rw [Set.indicator_apply]
    split
    · rfl
    · next ht =>
      have h₀ : 0 ≤ G.A j w / atState (u j) (G.m j) w := by
        apply nonneg_of_mul_nonneg_left _ (step_pos S j (B j) w)
        rw [← hw]
        exact hn
      have he := le_antisymm (le_of_not_gt (show ¬ 0 < G.A j w / atState (u j) (G.m j) w from ht)) h₀
      exact ((div_eq_zero_iff.mp he).resolve_right hm.ne').symm

theorem Grid.mesh_mass (G : Grid R S p B u d g) :
    Tendsto (fun j => (G.n j:ℝ)⁻¹ * ∫ w, d j w ∂(p j).prod dt₁) atTop (𝓝 0) := by
  simp_rw [G.drift_mass]
  have ht : Tendsto (fun j => (G.n j:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp G.grows)
  simpa only [zero_mul] using ht.mul_const (∫ t, totalRate R.L t ∂dt₁)

end LSV.RateApprox
