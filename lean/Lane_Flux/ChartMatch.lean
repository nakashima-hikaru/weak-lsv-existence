module

public import Lane_Flux.TerminalRate

@[expose] public section

/-!
# §8. Cancellation of γ and the hypotheses of the final square-test theorem
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal Classical
namespace LSV.BernsteinGrid

variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
  {γ : ℝ → ℝ} {S : Basis} {Y : Proc S (Vec d)} {U : Proc S ℝ}
open LSV.Young LSV.GridKernel LSV.Coordinates LSV.Identification

variable {K : Rows d} {R : Kernel ST V}

lemma terminalRate_point (M : Market D) (γ : ℝ → ℝ) (K : Rows d) (R : Kernel ST V)
    (t x : ℝ) (y : Vec d)
    (h : D.c (t,x) ≠ 0 →
      0 < γ t ∧ factorWeight M γ (t,y) = γ t * D.G (t,y) ∧
      0 < (m D K t x).toReal ∧
      meanVersion (marketAlpha D) R (t,phi x) = γ t * (m D K t x).toReal) :
    terminalRate M γ R (t,phi x,y) =
      (phi x)^2 * (1-phi x) * (A D K t x y)^2 := by
  change marketAlpha D (t,phi x) * factorWeight M γ (t,y) /
    meanVersion (marketAlpha D) R (t,phi x) = _
  rw [marketAlpha_phi,LSV.Product.alphaInterior,A]
  by_cases hc : D.c (t,x) = 0
  · simp [hc]
  obtain ⟨hg,hf,hm,he⟩ := h hc
  rw [he,hf,mul_pow,Real.sq_sqrt (div_nonneg (D.G_nonneg _) hm.le)]
  field_simp

theorem ChartMean.matchClock (hM : ChartMean M γ K R)
    (hu : Paths S D.T U (phi D.x₀)) (hy : Paths S D.T Y D.y₀)
    (hq : ∀ t ∈ Icc 0 D.T, S.P.map (U t) = (M.μ t).map phi)
    (hη : ∀ t ∈ Icc 0 D.T, S.P.map (Y t) = N.η t)
    (h : A1 M N) (hγ : Measurable γ) (hp : ∀ t ∈ M.active, 0 < γ t) :
    MatchClock D K U Y (terminalRate M γ R) := by
  have hx : MeasurePreserving (fun p : ℝ × S.Ω ↦ (p.1,inverse U p.1 p.2))
      ((dt D.T).prod S.P) M.occupationMeasure :=
    ⟨measurable_fst.prodMk (inverse_joint M hu),market_inverse_law hu hq⟩
  unfold ChartMean at hM
  unfold MatchClock
  filter_upwards [bounded_ae hu hq,hx.quasiMeasurePreserving.ae hM,
    factorWeight_true h hγ hp hy.joint hη] with p hu' hm hv
  have he := terminalRate_point M γ K R p.1 (inverse U p.1 p.2) (Y p.1 p.2) (by
    intro hc
    obtain ⟨ht,h0,hfin,hg⟩ := hm hc
    exact ⟨hp _ ht,hv ht,ENNReal.toReal_pos h0.ne' hfin.ne,hg⟩)
  have eqU : phi (inverse U p.1 p.2) = U p.1 p.2 := right_inv hu'
  rw [eqU] at he
  exact he

/-- All row-related inputs of nonempty_of_square, from the occupation
    of a positive label with a positive finite first moment on active rows. -/
theorem assembly_clock [IsMarkovKernel R] (hu : Paths S D.T U (phi D.x₀))
    (hy : Paths S D.T Y D.y₀) (hq : ∀ t ∈ Icc 0 D.T, S.P.map (U t) = (M.μ t).map phi)
    (hη : ∀ t ∈ Icc 0 D.T, S.P.map (Y t) = N.η t)
    (h : A1 M N) (hγ : Measurable γ) (hp : ∀ t ∈ M.active, 0 < γ t)
    (hl : LabelLaw M γ U Y R) (hm : ActiveLabel M R) :
    let g := terminalRate M γ R
    Measurable g ∧ Integrable (Function.uncurry (rate g U Y)) ((dt D.T).prod S.P) ∧
    ∃ K, Splits M S (inverse U) Y K ∧ ValidRows M K ∧ MatchClock D K U Y g := by
  obtain ⟨K,hr⟩ := inverse_splits hu hy hq
  have hc := chart_mean hr hu hy hq hη h hγ hp hl hm
  exact ⟨terminalRate_meas M hγ R,(terminalRate_mass hγ hu hy hl hm).1,K,hr,hc.valid,
    hc.matchClock hu hy hq hη h hγ hp⟩

theorem nonempty_of_label_square [IsMarkovKernel R] {B : Proc S (Vec r)}
    {W : Proc S ℝ} {C : ℝ}
    (hu : Paths S D.T U (phi D.x₀)) (hy : Paths S D.T Y D.y₀)
    (hb : SameInputLaw N S Y B) (hw : IsJointBrownian S D.T D.ρ W B)
    (hq : ∀ t ∈ Icc 0 D.T, S.P.map (U t) = (M.μ t).map phi)
    (h : A1 M N) (hγ : Measurable γ) (hp : ∀ t ∈ M.active, 0 < γ t)
    (hl : LabelLaw M γ U Y R) (hm : ActiveLabel M R) (hC : 0 ≤ C)
    (ht : ∀ s, DyadicEnd D.T s →
      SquareTests S W (state U Y) (boundedSigma (terminalRate M γ R)) s C
        (compensated (terminalRate M γ R) U Y s)) :
    Nonempty (Coupling M N) := by
  obtain ⟨hg,hi,K,hr,hv,hc⟩ :=
    assembly_clock hu hy hq hb.marginal h hγ hp hl hm
  exact nonempty_of_square hu hy hb hw hq hr hv hg hi hc hC ht

end LSV.BernsteinGrid
