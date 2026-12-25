module

public import Lane_Identification.LawTests
public import Lane_Rigidity.SqrtApprox

@[expose] public section

/-!
# §8. From the two rate estimates and weak joint convergence to the limiting test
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
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Ω → JointSpace Z}
    {Γ : ℕ → Type*} [∀ j, MeasurableSpace (Γ j)]
    {μ : (j : ℕ) → Measure (Γ j)} [∀ j, IsProbabilityMeasure (μ j)]
    {Jj : (j : ℕ) → Γ j → JointSpace Z}
    {y : ℝ → Z → E} {W : ℝ → Z → ℝ}
    {Q : Measure Z} [IsFiniteMeasure Q] {R : Reference} {S : Steps Q}
    {D : (j : ℕ) → Γ j × ℝ → ℝ} {d : Ω × ℝ → ℝ} {g : ℝ × ℝ → ℝ}

def stateRead (J : Ω → JointSpace Z) (p : Ω × ℝ) := readU p.2 (J p.1)
def baseRead (J : Ω → JointSpace Z) (ω : Ω) := (J ω).2

def rootGrid (J : Ω → JointSpace Z) (d : Ω × ℝ → ℝ) (n : ℕ) (p : Ω × ℝ) :=
  √((1 - stateRead J p + (n:ℝ)⁻¹)*d p)

def rootLimit (J : Ω → JointSpace Z) (d : Ω × ℝ → ℝ) (p : Ω × ℝ) :=
  √((1 - stateRead J p)*d p)

/- The harmless top clipping in the globally bounded path-space test can be
discarded under every law on which the price is nonnegative. -/
omit [IsProbabilityMeasure P] [BorelSpace Z] [MeasurableSpace Z]
    [SecondCountableTopology Z] in
lemma root_clip (ℓ : ℝ × ℝ × Z →ᵇ ℝ)
    (h : ∀ᵐ p ∂P.prod dt₁, stateRead J p ∈ Icc (0:ℝ) 1) (f : Ω × ℝ → ℝ) :
    energy P 1 f (rootAt ℓ ∘ observeClock J) =
      ∫ p, (f p - √(max (1-stateRead J p) 0 * ℓ (p.2,stateRead J p,baseRead J p.1)))^2
        ∂P.prod dt₁ := by
  apply integral_congr_ae
  filter_upwards [h] with p hp
  have hh : max (1-stateRead J p) 0 ≤ 1 := max_le (sub_le_self _ hp.1) zero_le_one
  change (f p - √(min 1 (max (1-stateRead J p) 0) * _) )^2 = _
  rw [min_eq_right hh]
  rfl

omit [IsProbabilityMeasure P] in
lemma sigma_lp {X : Ω × ℝ → ℝ} {L : ℝ} (hx : Measurable X)
    (hs : ∀ᵐ w ∂P.prod dt₁, X w ∈ Icc (0:ℝ) 1)
    (hm : Measurable d) (hi : Integrable d (P.prod dt₁))
    (hn : ∀ᵐ w ∂P.prod dt₁, 0 ≤ d w) (hL : 0 ≤ L) :
    MemLp (fun w => √((1-X w + L)*d w)) 2 (P.prod dt₁) := by
  apply mem_root (a := fun w => (1-X w + L)*d w)
  · refine (hi.const_mul (1+L)).mono' (by fun_prop) ?_
    filter_upwards [hs,hn] with w hw hh
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
      (add_nonneg (sub_nonneg.mpr hw.2) hL) hh)]
    exact mul_le_mul_of_nonneg_right (by gcongr; exact sub_le_self _ hw.1) hh
  · filter_upwards [hs,hn] with w hw hh
    exact mul_nonneg (add_nonneg (sub_nonneg.mpr hw.2) hL) hh

variable (q : ℝ × ℝ × E →ᵇ ℝ)

theorem matched_LawTests
    (G : RateApprox.Grid R S μ (fun j => baseRead (Jj j)) (fun j => stateRead (Jj j)) D g)
    (F : RateApprox.Terminal R S P (baseRead J) (stateRead J) d g)
    (hy : ∀ s, Continuous (y s)) (hW : ∀ s, Continuous (W s))
    (hρ : 0 ≤ ρ) (N : ℕ) (t : ℝ) (hB : 0 ≤ B)
    (hμ : Tendsto νj atTop (𝓝 ν)) (hc : ∀ᵐ w ∂(ν : Measure (JointSpace Z)), Continuous w.1)
    (hJ : MeasurePreserving J P (ν : Measure (JointSpace Z)))
    (hJj : ∀ j, MeasurePreserving (Jj j) (μ j) (νj j : Measure (JointSpace Z))) :
    MatchedApproximations μ P 1 t B (fun j => partialPay y W q ρ N t ∘ Jj j)
      (partialPay y W q ρ N t ∘ J) D (fun j => rootGrid (Jj j) (D j) (G.n j))
      (fun j => tiled (watch y q ρ) ρ N ∘ observeClock (Jj j)) d
      (rootLimit J d) (tiled (watch y q ρ) ρ N ∘ observeClock J) := by
  intro ε he
  obtain ⟨ℓ,_,hl⟩ := RateApprox.sqrtApprox_eventually G F he
  refine ⟨_,_,_,_,pull_rate_int ℓ hJ.measurable _,pull_root_lp ℓ hJ.measurable _,
    score_tendsto q ℓ hy hW ρ N t hB hμ hc hJ hJj,
    energy_tendsto q ℓ hy hρ N t hμ hc hJ hJj,?_⟩
  filter_upwards [hl] with j hj
  refine ⟨pull_rate_int ℓ (hJj j).measurable _,pull_root_lp ℓ (hJj j).measurable _,hj.1,?_⟩
  rw [root_clip ℓ (G.support j),root_clip ℓ F.support]
  exact hj.2

theorem limiting_test
    (G : RateApprox.Grid R S μ (fun j => baseRead (Jj j)) (fun j => stateRead (Jj j)) D g)
    (F : RateApprox.Terminal R S P (baseRead J) (stateRead J) d g)
    (hy : ∀ s, Continuous (y s)) (hW : ∀ s, Continuous (W s))
    (hρ : 0 ≤ ρ) (N : ℕ) (ht : t ≤ 1) (hB : 0 ≤ B)
    (hμ : Tendsto νj atTop (𝓝 ν)) (hc : ∀ᵐ w ∂(ν : Measure (JointSpace Z)), Continuous w.1)
    (hJ : MeasurePreserving J P (ν : Measure (JointSpace Z)))
    (hJj : ∀ j, MeasurePreserving (Jj j) (μ j) (νj j : Measure (JointSpace Z)))
    (hpre : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      score (μ j) t B (partialPay y W q ρ N t ∘ Jj j) (D j) ≤
        energy (μ j) t (rootGrid (Jj j) (D j) (G.n j))
          (tiled (watch y q ρ) ρ N ∘ observeClock (Jj j)) + ε) :
    score P t B (partialPay y W q ρ N t ∘ J) d ≤
      energy P t (rootLimit J d) (tiled (watch y q ρ) ρ N ∘ observeClock J) := by
  refine (matched_LawTests q G F hy hW hρ N t hB hμ hc hJ hJj).transfer ht hB
    ((partialPay_stable q hy hW ρ N t).1.comp hJ.measurable) F.drift.idrift ?_
    (pull_watch_lp q hJ.measurable hy hρ N t) ?_ hpre
  · have h := sigma_lp F.state F.support F.drift.md F.drift.idrift F.drift.nonneg (le_refl (0:ℝ))
    simp only [add_zero] at h
    exact h
  · refine Eventually.of_forall fun j => ⟨(partialPay_stable q hy hW ρ N t).1.comp
      (hJj j).measurable,G.dint j,?_,pull_watch_lp q (hJj j).measurable hy hρ N t⟩
    exact sigma_lp (G.state j) (G.support j) (G.dmeas j) (G.dint j) (G.dnn j)
      (inv_nonneg.mpr (Nat.cast_nonneg _))

end LSV.Identification
