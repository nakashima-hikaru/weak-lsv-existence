module

public import LSV.GridTight
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section

/-!
# §7. A direct J₁ proof of continuity of the limiting law

Closed jump constraints are passed to the limit by Portmanteau. This uses
no almost sure representation and does not assume continuity in advance.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace LSV.GridStop

def JumpsLE (r : ℝ) (x : SkorokhodD01) : Prop :=
  ∀ t : I, 0 < t → ∀ z : ℝ, Tendsto x (𝓝[<] t) (𝓝 z) → |x t - z| ≤ r

lemma JumpsLE.mono {r s : ℝ} {x : SkorokhodD01}
    (hx : JumpsLE r x) (hrs : r ≤ s) : JumpsLE s x :=
  fun t ht z hz ↦ (hx t ht z hz).trans hrs

lemma isClosed_jumps (r : ℝ) : IsClosed {x | JumpsLE r x} := by
  apply isClosed_of_closure_subset
  intro x hx t ht z hz
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.1 hx (ε/2) (half_pos hε)
  rw [dist_comm, SkorokhodD01.dist_eq] at hxy
  obtain ⟨l,hl⟩ := exists_timeChange01_skorokhodJ1Cost_lt hxy
  have hlt : 0 < l t := by simpa using l.strictMono ht
  obtain ⟨w,hw⟩ := y.cadlag.exists_tendsto_nhdsLT hlt
  have hwy := hy (l t) hlt w hw
  have near : ∀ u : I, |y (l u) - x u| ≤ ε/2 :=
    fun u ↦ (abs_apply_sub_le_skorokhodJ1Cost y x l u).trans hl.le
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hwz : |w-z| ≤ ε/2 :=
    le_of_tendsto ((hw.comp (l.tendsto_nhdsLT t)).sub hz).abs (Eventually.of_forall near)
  linarith [near t, abs_sub_comm (y (l t)) (x t),
    abs_sub_le (x t) (y (l t)) z, abs_sub_le (y (l t)) w z]

lemma continuous_zero_jumps {x : SkorokhodD01} (hx : JumpsLE 0 x) :
    Continuous x := by
  refine continuous_iff_continuousAt.2 (fun t ↦ continuousAt_iff_continuous_left'_right'.2
    ⟨?_,?_⟩)
  · rcases (show (0:I) ≤ t from t.property.1).eq_or_lt with he|ht
    · subst t
      rw [show Iio (0:I) = ∅ by ext; simp]
      simp [ContinuousWithinAt]
    obtain ⟨z,hz⟩ := x.cadlag.exists_tendsto_nhdsLT ht
    have hz' : x t = z := sub_eq_zero.mp (abs_nonpos_iff.mp (hx t ht z hz))
    rw [← hz'] at hz
    exact hz
  · rcases (show t ≤ (1:I) from t.property.2).eq_or_lt with he|ht
    · subst t
      rw [show Ioi (1:I) = ∅ by ext a; simp; exact a.property.2]
      simp [ContinuousWithinAt]
    exact x.cadlag.tendsto_nhdsGT ht

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z]
  {μ : ℕ → ProbabilityMeasure (SkorokhodD01 × Z)}
  {ν : ProbabilityMeasure (SkorokhodD01 × Z)}

lemma ae_closed_of_eventually (hμ : Tendsto μ atTop (𝓝 ν))
    {S : Set SkorokhodD01} (hs : IsClosed S)
    (he : ∀ᶠ n in atTop, ∀ᵐ z ∂(μ n : Measure (SkorokhodD01 × Z)), z.1 ∈ S) :
    ∀ᵐ z ∂(ν : Measure (SkorokhodD01 × Z)), z.1 ∈ S := by
  let A : Set (SkorokhodD01 × Z) := Prod.fst ⁻¹' S
  have ho : IsOpen Aᶜ := (hs.preimage continuous_fst).isOpen_compl
  have hzero : ∀ᶠ n in atTop,
      (μ n : Measure (SkorokhodD01 × Z)) Aᶜ = (0 : ℝ≥0∞) := he
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ ho
  rw [liminf_congr hzero, liminf_const] at h
  exact nonpos_iff_eq_zero.mp h

theorem continuous_limit (hμ : Tendsto μ atTop (𝓝 ν))
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hj : ∀ n, ∀ᵐ z ∂(μ n : Measure (SkorokhodD01 × Z)), JumpsLE (h n) z.1) :
    ∀ᵐ z ∂(ν : Measure (SkorokhodD01 × Z)), Continuous z.1 := by
  let b : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ha : ∀ k, ∀ᵐ z ∂(ν : Measure (SkorokhodD01 × Z)), JumpsLE (b k) z.1 := by
    intro k
    apply ae_closed_of_eventually hμ (isClosed_jumps (b k))
    filter_upwards [hh.eventually (gt_mem_nhds (show 0 < b k by unfold b; positivity))]
      with n hn
    filter_upwards [hj n] with z hz
    exact hz.mono hn.le
  filter_upwards [ae_all_iff.2 ha] with z hz
  apply continuous_zero_jumps
  intro t ht w hw
  exact ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall fun n ↦ hz n t ht w hw)

end LSV.GridStop
