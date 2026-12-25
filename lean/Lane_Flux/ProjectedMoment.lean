module

public import Lane_Flux.OccupationRows

@[expose] public section

/-!
# §8. From the limiting label law to positive finite conditional G on active rows

There is no assertion about the size of a row on which c vanishes.
In particular even an infinite mean on such a row is permitted.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal Classical
namespace LSV.BernsteinGrid

variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
  {γ : ℝ → ℝ} {S : Basis} {Y : Proc S (Vec d)} {U : Proc S ℝ}
open LSV.Young LSV.GridKernel LSV.Coordinates LSV.Identification

variable {K : Rows d} {R : Kernel ST V}

def observedTag (M : Market D) (γ : ℝ → ℝ) (U : Proc S ℝ) (Y : Proc S (Vec d))
    (p : ℝ × S.Ω) : ST × V :=
  ((p.1,U p.1 p.2),positive (factorWeight M γ (p.1,Y p.1 p.2)))

lemma observedTag_meas (M : Market D) (hγ : Measurable γ)
    (hu : Paths S D.T U (phi D.x₀)) (hy : Paths S D.T Y D.y₀) :
    Measurable (observedTag M γ U Y) :=
  (measurable_fst.prodMk hu.joint).prodMk
    (positive_meas.comp ((factorWeight_meas M hγ).comp (measurable_fst.prodMk hy.joint)))

def LabelLaw (M : Market D) (γ : ℝ → ℝ) (U : Proc S ℝ) (Y : Proc S (Vec d))
    (R : Kernel ST V) : Prop :=
  ((dt D.T).prod S.P).map (observedTag M γ U Y) = marketOcc M ⊗ₘ R

def ActiveLabel (M : Market D) (R : Kernel ST V) : Prop :=
  ∀ᵐ z ∂marketOcc M, 0 < marketAlpha D z →
    0 < firstMoment R z ∧ firstMoment R z < ∞

lemma bounded_ae (hu : Paths S D.T U (phi D.x₀))
    (hq : ∀ t ∈ Icc 0 D.T, S.P.map (U t) = (M.μ t).map phi) :
    ∀ᵐ p : ℝ × S.Ω ∂(dt D.T).prod S.P, U p.1 p.2 ∈ Ioo (0:ℝ) 1 := by
  have hm : MeasurableSet {p : ℝ × S.Ω | U p.1 p.2 ∈ Ioo (0:ℝ) 1} :=
    hu.joint measurableSet_Ioo
  unfold dt
  rw [Measure.ae_prod_iff_ae_ae hm]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact marginal_inside hu hq t (Ioc_subset_Icc_self ht)

lemma labelProjection_law (hr : Splits M S (inverse U) Y K) (hγ : Measurable γ)
    (hu : Paths S D.T U (phi D.x₀)) (hy : Paths S D.T Y D.y₀)
    (hq : ∀ t ∈ Icc 0 D.T, S.P.map (U t) = (M.μ t).map phi)
    (hr' : LabelLaw M γ U Y R) :
    (M.occupationMeasure ⊗ₘ K).map (labelProjection M γ) = marketOcc M ⊗ₘ R := by
  unfold LabelLaw at hr'
  rw [← hr.2,jointOccupation,Measure.map_map (labelProjection_meas M hγ)
    (inverse_joint_meas M hu hy),← hr']
  apply Measure.map_congr
  filter_upwards [bounded_ae hu hq] with p hp
  exact congrArg (fun u ↦ ((p.1,u),positive (factorWeight M γ (p.1,Y p.1 p.2)))) (right_inv hp)

def ChartMean (M : Market D) (γ : ℝ → ℝ) (K : Rows d) (R : Kernel ST V) : Prop :=
  ∀ᵐ z ∂M.occupationMeasure, D.c z ≠ 0 →
    z.1 ∈ M.active ∧ 0 < m D K z.1 z.2 ∧ m D K z.1 z.2 < ∞ ∧
      meanVersion (marketAlpha D) R (priceChart z) = γ z.1 * (m D K z.1 z.2).toReal

lemma finite_factor_of_scaled {x y : ℝ≥0∞} (hx : 0 < x)
    (h : 0 < x*y ∧ x*y < ∞) : 0 < y ∧ y < ∞ := by
  constructor
  · apply pos_iff_ne_zero.mpr
    intro hz
    exact h.1.ne' (by rw [hz,mul_zero])
  · refine lt_of_le_of_ne le_top ?_
    intro hz
    exact h.2.ne (by rw [hz,ENNReal.mul_top hx.ne'])

theorem chart_mean [IsMarkovKernel R] (hr : Splits M S (inverse U) Y K)
    (hu : Paths S D.T U (phi D.x₀)) (hy : Paths S D.T Y D.y₀)
    (hq : ∀ t ∈ Icc 0 D.T, S.P.map (U t) = (M.μ t).map phi)
    (hη : ∀ t ∈ Icc 0 D.T, S.P.map (Y t) = N.η t)
    (h : A1 M N) (hγ : Measurable γ) (hp : ∀ t ∈ M.active, 0 < γ t)
    (hl : LabelLaw M γ U Y R) (hm : ActiveLabel M R) : ChartMean M γ K R := by
  let := hr.1
  have he := conditional_moment_chart hγ (labelProjection_law hr hγ hu hy hq hl)
  have hs := weightMean_scale hr hu hy hη h hγ hp
  unfold ActiveLabel at hm
  unfold ChartMean
  filter_upwards [he,hs,market_active_ae M,(marketChart_preserves M).quasiMeasurePreserving.ae hm]
    with z he' hs' ha hμ hc
  have ht := ha hc
  have hα := (marketAlpha_active D z).mpr hc
  have hi := hμ hα
  have hEq : firstMoment R (priceChart z) = ENNReal.ofReal (γ z.1) * m D K z.1 z.2 :=
    he'.trans (hs' ht)
  have hfin := finite_factor_of_scaled (y := m D K z.1 z.2)
    (ENNReal.ofReal_pos.mpr (hp _ ht)) (by rw [← hEq]; exact hi)
  refine ⟨ht,hfin.1,hfin.2,?_⟩
  rw [meanVersion_on hα hi,hEq,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hp _ ht).le]

theorem ChartMean.valid (h : ChartMean M γ K R) : ValidRows M K := by
  rw [ValidRows,Market.weighted,ae_withDensity_iff (D.cm.pow_const 2).ennreal_ofReal]
  filter_upwards [h] with z hz hc
  have hi := hz (sq_pos_iff.mp (ENNReal.ofReal_ne_zero_iff.mp hc))
  exact ⟨hi.2.1,hi.2.2.1⟩

end LSV.BernsteinGrid
