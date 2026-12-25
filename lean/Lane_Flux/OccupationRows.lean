module

public import Lane_Flux.ConditionalPush
public import Lane_Identification.Assembly

@[expose] public section

/-!
# §8. Price marginals, factor rows, and recovery of γG before cancellation
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal Classical
namespace LSV.BernsteinGrid

variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
  {γ : ℝ → ℝ} {S : Basis} {Y : Proc S (Vec d)} {U : Proc S ℝ}
open LSV.Young LSV.GridKernel LSV.Coordinates LSV.Identification

lemma occupation_of_marginals {T : ℝ} {S' : Basis} {X : Proc S ℝ} {X' : Proc S' ℝ}
    (hx : Measurable (fun z : ℝ × S.Ω ↦ X z.1 z.2))
    (hx' : Measurable (fun z : ℝ × S'.Ω ↦ X' z.1 z.2))
    (h : ∀ t ∈ Icc 0 T, S.P.map (X t) = S'.P.map (X' t)) :
    occupation S T X = occupation S' T X' := by
  have hm := measurable_fst.prodMk hx
  have hm' := measurable_fst.prodMk hx'
  ext A hA
  rw [occupation,occupation,Measure.map_apply hm hA,Measure.map_apply hm' hA,
    Measure.prod_apply (hm hA),Measure.prod_apply (hm' hA),dt]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hAt : MeasurableSet (Prod.mk t ⁻¹' A) := measurable_prodMk_left hA
  have he := congrArg (fun ν : Measure ℝ ↦ ν (Prod.mk t ⁻¹' A)) (h t (Ioc_subset_Icc_self ht))
  rw [Measure.map_apply (slice_joint hx t) hAt,Measure.map_apply (slice_joint hx' t) hAt] at he
  exact he

lemma inverse_joint (_M : Market D) (hu : Paths S D.T U (phi D.x₀)) :
    Measurable (fun z : ℝ × S.Ω ↦ inverse U z.1 z.2) :=
  inv_meas.comp hu.joint

lemma market_inverse_law (hu : Paths S D.T U (phi D.x₀))
    (hq : ∀ t ∈ Icc 0 D.T, S.P.map (U t) = (M.μ t).map phi) :
    occupation S D.T (inverse U) = M.occupationMeasure :=
  occupation_of_marginals (X := inverse U) (X' := M.X)
    (inverse_joint M hu) M.equation.paths.joint (inverse_marginal hu hq)

lemma inverse_joint_meas (M : Market D) (hu : Paths S D.T U (phi D.x₀))
    (hy : Paths S D.T Y D.y₀) :
    Measurable (fun p : ℝ × S.Ω ↦ ((p.1,inverse U p.1 p.2),Y p.1 p.2)) :=
  (measurable_fst.prodMk (inverse_joint M hu)).prodMk hy.joint

theorem inverse_splits (hu : Paths S D.T U (phi D.x₀)) (hy : Paths S D.T Y D.y₀)
    (hq : ∀ t ∈ Icc 0 D.T, S.P.map (U t) = (M.μ t).map phi) :
    ∃ K, Splits M S (inverse U) Y K := by
  let := finite_dt D.T
  let μ := jointOccupation S D.T (inverse U) Y
  have hμ : IsFiniteMeasure μ := by unfold μ jointOccupation; infer_instance
  have he : μ.fst = M.occupationMeasure :=
    (Measure.fst_map_prodMk (measurable_fst.prodMk (inverse_joint M hu))
      hy.joint).trans (market_inverse_law hu hq)
  refine ⟨μ.condKernel,inferInstance,?_⟩
  rw [← he]
  exact (μ.disintegrate μ.condKernel).symm

lemma weightMean_scale {K : Rows d} (hr : Splits M S (inverse U) Y K)
    (hu : Paths S D.T U (phi D.x₀)) (hy : Paths S D.T Y D.y₀)
    (hη : ∀ t ∈ Icc 0 D.T, S.P.map (Y t) = N.η t)
    (h : A1 M N) (hγ : Measurable γ) (hp : ∀ t ∈ M.active, 0 < γ t) :
    ∀ᵐ z ∂M.occupationMeasure, z.1 ∈ M.active →
      weightMean M γ K z = ENNReal.ofReal (γ z.1) * m D K z.1 z.2 := by
  let := hr.1
  let := finite_marketOcc M
  have hE : ∀ᵐ p ∂M.occupationMeasure ⊗ₘ K, p.1.1 ∈ M.active →
      weightLevel M γ p = γ p.1.1 * D.G (p.1.1,p.2) := by
    have hp' : MeasurableSet {p : ST × Vec d | p.1.1 ∈ M.active →
        weightLevel M γ p = γ p.1.1 * D.G (p.1.1,p.2)} :=
      MeasurableSet.imp ((measurable_fst.comp measurable_fst) (measurable_active M))
        (measurableSet_eq_fun (weightLevel_meas M hγ)
          ((hγ.comp (measurable_fst.comp measurable_fst)).mul
            (D.Gm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
    rw [← hr.2,jointOccupation,ae_map_iff (inverse_joint_meas M hu hy).aemeasurable hp']
    exact factorWeight_true h hγ hp hy.joint hη
  filter_upwards [Measure.ae_ae_of_ae_compProd hE] with z hz ht
  unfold weightMean m
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (hz.mono fun y he ↦ ?_)
  exact (congrArg ENNReal.ofReal (he ht)).trans (ENNReal.ofReal_mul (hp _ ht).le)

end LSV.BernsteinGrid
