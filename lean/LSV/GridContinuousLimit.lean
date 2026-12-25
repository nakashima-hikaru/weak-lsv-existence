module

public import LSV.BaseTestLimit
public import LSV.BernsteinLimit

@[expose] public section

/-!
# §7. From the exact finite-state input to the continuous joint limit

This joins the grid extraction, the Bernstein marginal argument, and the
time-base test limit. The construction of those finite inputs is a
separate task.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval BoundedContinuousFunction

namespace LSV.GridStop

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] [CompleteSpace Z]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {ℱ : (n : ℕ) → Filtration I (inferInstance : MeasurableSpace (Ω n))}
  {X : (n : ℕ) → Ω n → SkorokhodD01}
  {B : (n : ℕ) → Ω n → Z} {Q : ProbabilityMeasure Z}
  {q : I → ProbabilityMeasure ℝ}

/-- Results at (pathlimit), including all fixed-time laws, with the full base
retained. This is not yet the diffusion equation. -/
structure ContinuousLimit (q : I → ProbabilityMeasure ℝ)
    (Q : ProbabilityMeasure Z) (M : ℕ → ProbabilityMeasure (SkorokhodD01 × Z))
    (ν : ProbabilityMeasure (SkorokhodD01 × Z)) : Prop where
  weak : Tendsto M atTop (𝓝 ν)
  fixed : ∀ n, (M n).map Prod.snd = Q
  base : ν.map Prod.snd = Q
  paths : ∀ᵐ z ∂(ν : Measure (SkorokhodD01 × Z)), Continuous z.1 ∧
    ∀ t : I, z.1 t ∈ Icc (0:ℝ) 1
  marginals : ∀ t, ν.map (fun w ↦ w.1 t) = q t

theorem pathlimit_marginals (D : ∀ n, Dynamics (P n) (ℱ n) (X n)) (hui : RateUI D)
    (hb : ∀ n, Measurable (B n)) (hQ : ∀ n, (P n).map (B n) = (Q : Measure Z))
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hj : ∀ n, ∀ᵐ ω ∂P n, JumpsLE (1 / (N n:ℝ)) (X n ω))
    (hq : ∀ t, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Icc (0:ℝ) 1)
    (hm : ∀ n t, BernsteinGrid.NodeLaw (q t)
      ((jointLaw (P n) (X n) (B n)).map (fun w ↦ w.1 t)) (N n)) :
    ∃ (ν : ProbabilityMeasure (SkorokhodD01 × Z)) (φ : ℕ → ℕ),
      StrictMono φ ∧ ContinuousLimit q Q
        (fun k ↦ jointLaw (P (φ k)) (X (φ k)) (B (φ k))) ν := by
  have hh : Tendsto (fun n ↦ 1 / (N n:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Pi.inv_def, Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hN).inv_tendsto_atTop
  obtain ⟨ν,φ,hφ,hμ,hν,hc⟩ := pathlimit D hui hb hQ hh hj
  refine ⟨ν,φ,hφ,hμ,fun n ↦ jointLaw_second D hb hQ (φ n),hν,hc,?_⟩
  intro t
  apply identify_marginal hμ (hc.mono (fun _ h ↦ h.1))
  exact BernsteinGrid.nodeLaw_limit (hq t) (hN.comp hφ.tendsto_atTop)
    (fun k ↦ hm (φ k) t)

end LSV.GridStop
