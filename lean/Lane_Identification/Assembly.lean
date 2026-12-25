module

public import Lane_Identification.FactorLaw
public import Lane_Identification.Inverse

@[expose] public section

/-!
# Assembly of §8 on the actual limiting basis

The inputs here are the occupation-row statements, the bounded marginal
and prescribed path laws, and the dyadic quadratic inequalities. In
particular neither stochastic equation nor either martingale test is a
hypothesis.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal

namespace LSV.Identification

open LSV.Coordinates

variable {S : Basis} {U W : Proc S ℝ} {d r : ℕ} {D : Data d r} {M : Market D}
  {N : Factor D} {R : Rows d} {Y : Proc S (Vec d)} {B : Proc S (Vec r)}
  {g : ℝ × ℝ × Vec d → ℝ}

lemma marginal_inside (hu : Paths S D.T U (phi D.x₀))
    (hq : ∀ t ∈ Icc 0 D.T, S.P.map (U t) = (M.μ t).map phi) :
    ∀ t ∈ Icc 0 D.T, ∀ᵐ ω ∂S.P, U t ω ∈ Ioo (0:ℝ) 1 := by
  intro t ht
  have hh : Measurable (U t) := hu.joint.comp (measurable_const.prodMk measurable_id)
  rw [← ae_map_iff hh.aemeasurable (p := fun u => u ∈ Ioo (0:ℝ) 1) measurableSet_Ioo,
    hq t ht,ae_map_iff phi_continuous.measurable.aemeasurable (p := fun u => u ∈ Ioo (0:ℝ) 1) measurableSet_Ioo]
  exact Eventually.of_forall interior

lemma inverse_marginal (hu : Paths S D.T U (phi D.x₀))
    (hq : ∀ t ∈ Icc 0 D.T, S.P.map (U t) = (M.μ t).map phi) :
    ∀ t ∈ Icc 0 D.T, S.P.map (inverse U t) = M.μ t := by
  intro t ht
  have hh : Measurable (U t) := hu.joint.comp (measurable_const.prodMk measurable_id)
  change S.P.map (invPhi ∘ U t) = _
  rw [← Measure.map_map inv_meas hh,hq t ht,Measure.map_map inv_meas phi_continuous.measurable,
    show invPhi ∘ phi = id from funext left_inv, Measure.map_id]

/-- The occupation identity required to change from U to log-price.
It imposes no restriction on any denominator at a zero coefficient. -/
def MatchClock (D : Data d r) (R : Rows d) (U : Proc S ℝ) (Y : Proc S (Vec d))
    (g : ℝ × ℝ × Vec d → ℝ) : Prop :=
  ∀ᵐ p : ℝ × S.Ω ∂(dt D.T).prod S.P, rate g U Y p.1 p.2 =
    (U p.1 p.2)^2 * (1-U p.1 p.2) *
      (A D R p.1 (inverse U p.1 p.2) (Y p.1 p.2))^2

lemma matched_coefficients (hu : Paths S D.T U (phi D.x₀))
    (hq : ∀ t ∈ Icc 0 D.T, S.P.map (U t) = (M.μ t).map phi)
    (hc : MatchClock D R U Y g) :
    (∀ᵐ p : ℝ × S.Ω ∂(dt D.T).prod S.P, 0 ≤ rate g U Y p.1 p.2) ∧
    (∀ᵐ p : ℝ × S.Ω ∂(dt D.T).prod S.P,
      inverseSigma (U p.1 p.2) (rate g U Y p.1 p.2) =
      A D R p.1 (inverse U p.1 p.2) (Y p.1 p.2)) := by
  have hi : ∀ᵐ p : ℝ × S.Ω ∂(dt D.T).prod S.P, U p.1 p.2 ∈ Ioo (0:ℝ) 1 := by
    have hmeas : MeasurableSet {p : ℝ × S.Ω | U p.1 p.2 ∈ Ioo (0:ℝ) 1} :=
      hu.joint measurableSet_Ioo
    unfold dt
    rw [Measure.ae_prod_iff_ae_ae hmeas]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact marginal_inside hu hq t ⟨ht.1.le,ht.2⟩
  constructor
  · filter_upwards [hi,hc] with p hp h
    rw [h]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hp.2.le)) (sq_nonneg _)
  filter_upwards [hi,hc] with p hp h
  have hl := mul_pos (sq_pos_of_pos hp.1) (sub_pos.mpr hp.2)
  unfold inverseSigma
  rw [h,mul_div_cancel_left₀ _ hl.ne',Real.sqrt_sq]
  exact mul_nonneg (D.c_nonneg _) (Real.sqrt_nonneg _)

theorem nonempty_of_square {K : ℝ}
    (hu : Paths S D.T U (phi D.x₀)) (hy : Paths S D.T Y D.y₀)
    (hb : SameInputLaw N S Y B) (hw : IsJointBrownian S D.T D.ρ W B)
    (hq : ∀ t ∈ Icc 0 D.T, S.P.map (U t) = (M.μ t).map phi)
    (hr : Splits M S (inverse U) Y R) (hv : ValidRows M R)
    (hg : Measurable g)
    (hi : Integrable (Function.uncurry (rate g U Y)) ((dt D.T).prod S.P))
    (hc : MatchClock D R U Y g)
    (hK : 0 ≤ K)
    (ht : ∀ s, DyadicEnd D.T s → SquareTests S W (state U Y) (boundedSigma g) s K
      (compensated g U Y s)) :
    Nonempty (Coupling M N) := by
  let _ : IsMarkovKernel R := hr.1
  obtain ⟨hn,he⟩ := matched_coefficients hu hq hc
  have hx := scalar_congr (G := fun t ω => A D R t (inverse U t ω) (Y t ω))
    (scalar_of_square D.hT.le hu hy hw.1 hg hi hn
    (marginal_inside hu hq) hK ht) he
  have hm := inverse_marginal hu hq
  have hs := scalar_super D.hT.le hw.1 (state_paths hx.paths hy) (measurable_A D R) hx
  exact ⟨⟨S,inverse U,Y,W,B,R,hr,hv,measurable_mean D R,measurable_A D R,hb,hw,
    hx,factor_of_input_law hy hb,fun t h => ⟨hm t h,hb.marginal t h⟩,
    martingale_iff hx.paths M.equation.paths hs (market_super M) hm⟩⟩

end LSV.Identification
