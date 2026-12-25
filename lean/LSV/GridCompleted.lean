module

public import LSV.GridRowMoments
public import LSV.FillSum

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped NNReal unitInterval
namespace LSV.BernsteinGrid.Block
open Arrows
variable {ι : Type*} [Fintype ι] {N : ℕ} (B : Block ι N)

open Identification ProbabilityTheory TauCeti TauCeti.Probability

/-- The cloud is a finite chain driver. The additional, independent
coordinate fills exactly the complementary variance clock. -/
abbrev Segment (N : ℕ) := Cloud N × TailSpace
abbrev auxLaw (i : ι) := Fill.ext (B.law i)
abbrev auxF (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) :=
  Fill.joined (B.fillClock i k₀ hκ) tailF

def Khat (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) :=
  Fill.plus (B.fillClock i k₀ hκ) (fun t ↦ B.Hrow i k₀ κ (B.time t))

theorem Khat_mart (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) :
    Martingale (B.Khat i k₀ hκ) (B.auxF i k₀ hκ) (B.auxLaw i) :=
  Fill.plus_mart _ (B.Hrow_mart i k₀ hκ)

theorem Khat_bracket (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) :
    Martingale (fun t ω ↦ B.Khat i k₀ hκ t ω ^ 2 - (B.b - B.s) * (t:ℝ))
      (B.auxF i k₀ hκ) (B.auxLaw i) :=
  Fill.plus_bracket _ (B.Hrow_mart i k₀ hκ) (b:=fun t ↦ (B.b - B.s) * (t:ℝ))
    (B.Hrow_bracket i k₀ hκ)

theorem Khat_cross (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) :
    Martingale (fun t (x : Segment N) ↦ B.Mrow i k₀ (B.time t) x.1 * B.Khat i k₀ hκ t x -
      B.rootSum i k₀ κ (B.time t) x.1) (B.auxF i k₀ hκ) (B.auxLaw i) :=
  Fill.plus_cross _ (B.restrict_mart (B.Mrow_mart i k₀)) (fun _t ↦ B.Mrow_sq_int i k₀ _)
    (B.MH_cross i k₀ hκ)

theorem Khat_start (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᵐ x ∂B.auxLaw i, B.Khat i k₀ hκ 0 x = 0 := by
  have h : ∀ᵐ x ∂B.auxLaw i, B.Hrow i k₀ κ B.s x.1 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae (B.Hrow_start i k₀ κ)
  filter_upwards [h] with x hx
  simp [Khat,Fill.plus,Fill.W,Fill.noise,hx,gluedWienerProcess_zero]

end LSV.BernsteinGrid.Block
