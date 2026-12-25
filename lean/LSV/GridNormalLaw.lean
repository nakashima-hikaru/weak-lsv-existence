module

public import LSV.GridCompleted
public import LSV.NormalRescale

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped NNReal unitInterval
namespace LSV.BernsteinGrid.Block
open Arrows
variable {ι : Type*} [Fintype ι] {N : ℕ} (B : Block ι N)

open Identification ProbabilityTheory TauCeti TauCeti.Probability

lemma Hrow_paths (hl : B.s < B.b) (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) (ω : Cloud N) :
    IsCadlag (fun t ↦ B.Hrow i k₀ κ (B.time t) ω) :=
  (B.good_norm i k₀ hκ).paths measurable_fst (B.marks i).nonatomic ω
    B.time_cont (B.time_strict hl)

lemma W_paths (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) (x : Segment N) :
    Continuous (fun t ↦ Fill.W (B.fillClock i k₀ hκ) t x) :=
  (continuous_gluedWienerProcess x.2).comp (B.fill_cont i k₀ hκ x.1)

theorem Khat_paths (hl : B.s < B.b) (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ)
    (x : Segment N) : IsCadlag (fun t ↦ B.Khat i k₀ hκ t x) :=
  (B.Hrow_paths hl i k₀ hκ x.1).add (B.W_paths i k₀ hκ x).isCadlag

theorem Khat_jumps (hl : B.s < B.b) (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᵐ x ∂B.auxLaw i, ∀ t : I,
      |B.Khat i k₀ hκ t x - Function.leftLim (fun u ↦ B.Khat i k₀ hκ u x) t| ≤
        (Real.sqrt κ)⁻¹ * (N:ℝ)⁻¹ := by
  have ht : ∀ᵐ x ∂B.auxLaw i, DistinctTimes Prod.fst x.1 :=
    Measure.quasiMeasurePreserving_fst.ae (B.no_ties i)
  filter_upwards [ht] with x hω t
  have he := NormalStep.continuous_fill (B.Hrow_paths hl i k₀ hκ x.1) (B.W_paths i k₀ hκ x) t
  exact (congrArg abs he).trans_le ((B.good_norm i k₀ hκ).jumps
    measurable_fst (B.marks i).nonatomic hω (by positivity)
    (fun e ↦ B.norm_bound i k₀ hκ e x.1) B.time_cont (B.time_strict hl) t)

/-- §6: the actual row, on its own probability space, meets Lemma 6.1.
The bound is uniform in the rates, start node, and label. -/
theorem standardized_row (hl : B.s < B.b) (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) :
    NormalStep.SmallJumps
      (fun t x ↦ B.Khat i k₀ hκ t x / √(B.b - B.s)) (B.auxF i k₀ hκ) (B.auxLaw i)
      ((N:ℝ)⁻¹ / √(κ * (B.b - B.s))) := by
  have he : (N:ℝ)⁻¹ / √(κ * (B.b - B.s)) =
      ((Real.sqrt κ)⁻¹ * (N:ℝ)⁻¹) / √(B.b - B.s) := by
    rw [Real.sqrt_mul hκ.le,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
    ring
  rw [he]
  exact NormalStep.rescale_row (sub_pos.2 hl) (B.Khat_start i k₀ hκ)
    (B.Khat_mart i k₀ hκ) (B.Khat_bracket i k₀ hκ)
    (ae_of_all _ (B.Khat_paths hl i k₀ hκ)) (B.Khat_jumps hl i k₀ hκ)

end LSV.BernsteinGrid.Block
