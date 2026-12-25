module

public import Lane_Identification.GridPacket
public import Lane_Identification.BoundedEquation

@[expose] public section

/-!
# §8. Capped dyadic inequalities on the limiting basis

Only the actual terminal observation, with its own joint distribution, enters
the compensated drift and variance. In particular the martingales on the
approximating spaces need not be coupled to a limiting Brownian motion.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open scoped ENNReal BoundedContinuousFunction unitInterval

namespace LSV.Identification

open RateControl

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z]
    {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {ρ B t : ℝ} {N : ℕ}
    {ν : ProbabilityMeasure (JointSpace Z)}
    {νj : ℕ → ProbabilityMeasure (JointSpace Z)}
    {Γ : ℕ → Type*} [∀ j, MeasurableSpace (Γ j)]
    {μ : (j : ℕ) → Measure (Γ j)} [∀ j, IsProbabilityMeasure (μ j)]
    {Jj : (j : ℕ) → Γ j → JointSpace Z}
    {y : ℝ → Z → E} {W : ℝ → Z → ℝ}
    {Q : Measure Z} [IsFiniteMeasure Q] {R : Reference} {S : Steps Q}
    {D : (j : ℕ) → Γ j × ℝ → ℝ} {g : ℝ × ℝ → ℝ}

/-- A subsequence is allowed. There is no loss of generality from
using only eventual packets for each tolerance and minimum time depth. -/
def GridPackets (μ : (j : ℕ) → Measure (Γ j)) (Jj : (j : ℕ) → Γ j → JointSpace Z)
    (D : (j : ℕ) → Γ j × ℝ → ℝ) (y : ℝ → Z → E) (W : ℝ → Z → ℝ) (n : ℕ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, ∀ᶠ j in atTop,
      ∃ i : ℕ, m ≤ i ∧ GridPacket (μ j) (Jj j) (D j) y W (n j) i δ

omit [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E]
    [∀ j, IsProbabilityMeasure (μ j)] in
lemma GridPackets.of_seq {n depth : ℕ → ℕ}
    (hd : Tendsto depth atTop atTop)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      GridPacket (μ j) (Jj j) (D j) y W (n j) (depth j) δ) :
    GridPackets μ Jj D y W n := by
  intro δ hδ m
  filter_upwards [hd.eventually (eventually_ge_atTop m),h δ hδ] with j hj h'j
  exact ⟨_,hj,h'j⟩

lemma dyadic_mem (he : DyadicEnd 1 t) : t ∈ Ioc (0:ℝ) 1 := by
  obtain ⟨n,k,_,hk,hk',rfl⟩ := he
  have hh := Lag.mesh_pos zero_lt_one n
  exact ⟨show 0 < (k:ℝ) * Lag.mesh 1 n by positivity,
    (node_mono hh.le hk').trans (last_node 1 n).le⟩

omit [IsFiniteMeasure Q] [SecondCountableTopology Z] in
theorem GridPackets.test
    (G : RateApprox.Grid R S μ (fun j => baseRead (Jj j)) (fun j => stateRead (Jj j)) D g)
    (hy : ∀ s, Continuous (y s)) (hW : ∀ s, Continuous (W s))
    (hJj : ∀ j, Measurable (Jj j))
    (ha : GridPackets μ Jj D y W G.n)
    (ht : DyadicEnd 1 t) (q : ℝ × ℝ × E →ᵇ ℝ) (n : ℕ) (hB : 0 ≤ B) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      score (μ j) t B (partialPay y W q (Lag.mesh t n) (2^n) t ∘ Jj j) (D j) ≤
        energy (μ j) t (rootGrid (Jj j) (D j) (G.n j))
          (tiled (watch y q (Lag.mesh t n)) (Lag.mesh t n) (2^n) ∘ observeClock (Jj j)) + ε := by
  intro ε he
  let C := ‖q‖ * (2 * (∫ p, D 0 p ∂(μ 0).prod dt₁) + 3)
  have hs : Tendsto (fun δ : ℝ => δ * C) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const C :
      Tendsto (fun δ : ℝ => δ*C) (𝓝[>] (0:ℝ)) (𝓝 (0*C)))
  obtain ⟨δ,hδ,hδε⟩ := (eventually_mem_nhdsWithin.and (hs.eventually_lt_const he)).exists
  obtain ⟨m,hm⟩ := eventually_atTop.1 (align_dyadic ht n)
  filter_upwards [ha δ hδ m] with j hj
  obtain ⟨i,hi,hp⟩ := hj
  obtain ⟨r,hr,heq,hN⟩ := hm i hi
  have hl := hp.bound (hJj j) hy hW q hB (dyadic_mem ht).2 (G.dint j) hδ (G.support j)
    (G.dnn j) hr heq hN (last_node t n)
  rw [G.drift_mass j, ← G.drift_mass 0] at hl
  exact hl.trans (add_le_add le_rfl hδε.le)

variable {L : Basis} {J : L.Ω → JointSpace Z} {d : L.Ω × ℝ → ℝ}
  {f : ℝ × ℝ × E → ℝ}

def finalU (L : Basis) (J : L.Ω → JointSpace Z) : Proc L ℝ :=
  fun t ω => readU t (J ω)

def finalY (L : Basis) (J : L.Ω → JointSpace Z) (y : ℝ → Z → E) : Proc L E :=
  fun t ω => y t (baseRead J ω)

def finalW (L : Basis) (J : L.Ω → JointSpace Z) (W : ℝ → Z → ℝ) : Proc L ℝ :=
  fun t ω => W t (baseRead J ω)

omit [SecondCountableTopology Z] [BorelSpace Z] [MeasurableSpace Z] [MetricSpace Z]
    [SecondCountableTopology E] [BorelSpace E] [MeasurableSpace E] in
lemma score_eq_test
    (hmatch : d =ᵐ[L.P.prod dt₁] fun p => rate f (finalU L J) (finalY L J y) p.2 p.1)
    (q : ℝ × ℝ × E →ᵇ ℝ) (n : ℕ) (ht : t ≤ 1) (B : ℝ) (W : ℝ → Z → ℝ) :
    score L.P t B (partialPay y W q (Lag.mesh t n) (2^n) t ∘ J) d =
      ∫ ω, min ((compensated f (finalU L J) (finalY L J y) t ω -
        sampleSum (finalW L J W) (state (finalU L J) (finalY L J y)) q t n ω)^2) B ∂L.P := by
  apply integral_congr_ae
  have ha := Measure.ae_ae_of_ae_prod (ae_mono (segment_mono L.P ht) hmatch)
  filter_upwards [ha] with ω hω
  change min (((finalU L J t ω - finalU L J 0 ω) -
      sampleSum (finalW L J W) (state (finalU L J) (finalY L J y)) q t n ω +
      (∫ s in Ioc 0 t, d (ω,s)))^2) B = _
  have hh : (∫ s in Ioc 0 t, d (ω,s)) =
      ∫ s in Ioc 0 t, rate f (finalU L J) (finalY L J y) s ω := integral_congr_ae hω
  rw [hh]
  unfold compensated
  congr 2
  ring

omit [IsFiniteMeasure Q] [SecondCountableTopology Z] in
lemma energy_eq_test
    (F : RateApprox.Terminal R S L.P (baseRead J) (stateRead J) d g)
    (hy : ∀ s, Continuous (y s)) (hJ : Measurable J)
    (hmatch : d =ᵐ[L.P.prod dt₁] fun p => rate f (finalU L J) (finalY L J y) p.2 p.1)
    (q : ℝ × ℝ × E →ᵇ ℝ) (n : ℕ) (ht : t ∈ Ioc (0:ℝ) 1) :
    energy L.P t (rootLimit J d) (tiled (watch y q (Lag.mesh t n))
      (Lag.mesh t n) (2^n) ∘ observeClock J) =
      cost L.P t (observed (state (finalU L J) (finalY L J y)) (boundedSigma f))
        (sampled (state (finalU L J) (finalY L J y)) q t n) := by
  have hm := sigma_lp F.state F.support F.drift.md F.drift.idrift F.drift.nonneg
    (le_refl (0:ℝ))
  simp only [add_zero] at hm
  have hf : MemLp (rootLimit J d) 2 (segmentLaw L.P 0 t) :=
    hm.mono_measure (segment_mono L.P ht.2)
  have hg := pull_watch_lp (P := L.P) q hJ hy (Lag.mesh_pos ht.1 n).le (2^n) t
  unfold energy
  refine (integral_prod _ (hf.sub hg).integrable_sq).trans ?_
  apply integral_congr_ae
  have ha := Measure.ae_ae_of_ae_prod (ae_mono (segment_mono L.P ht.2) hmatch)
  filter_upwards [ha] with ω hω
  apply integral_congr_ae
  filter_upwards [hω] with s hs
  change (√((1-stateRead J (ω,s)) * d (ω,s)) - _)^2 = _
  rw [hs]
  rfl

/-- **(squareLower) and the limiting squared test, actual filtration.**
The state and Brownian coordinates are read from J on L; the only limit
hypothesis on prices is a.e. continuity under the joint law. -/
theorem gridToSquare
    (G : RateApprox.Grid R S μ (fun j => baseRead (Jj j)) (fun j => stateRead (Jj j)) D g)
    (F : RateApprox.Terminal R S L.P (baseRead J) (stateRead J) d g)
    (hy : ∀ s, Continuous (y s)) (hW : ∀ s, Continuous (W s))
    (hμ : Tendsto νj atTop (𝓝 ν)) (hc : ∀ᵐ w ∂(ν : Measure (JointSpace Z)), Continuous w.1)
    (hJ : MeasurePreserving J L.P (ν : Measure (JointSpace Z)))
    (hJj : ∀ j, MeasurePreserving (Jj j) (μ j) (νj j : Measure (JointSpace Z)))
    (ha : GridPackets μ Jj D y W G.n)
    (hmatch : d =ᵐ[L.P.prod dt₁] fun p => rate f (finalU L J) (finalY L J y) p.2 p.1) :
    ∀ t, DyadicEnd 1 t → SquareTests L (finalW L J W) (state (finalU L J) (finalY L J y))
      (boundedSigma f) t 1 (compensated f (finalU L J) (finalY L J y) t) := by
  intro t ht q n B hB
  have h := dyadic_mem ht
  have hl := limiting_test q G F hy hW (Lag.mesh_pos h.1 n).le (2^n) h.2 hB hμ hc hJ hJj
    (GridPackets.test G hy hW (fun j => (hJj j).measurable) ha ht q n hB)
  rw [score_eq_test hmatch q n h.2 B W, energy_eq_test F hy hJ.measurable hmatch q n h] at hl
  rw [one_mul]
  exact hl

end LSV.Identification
