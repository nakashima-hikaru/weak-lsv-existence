module

public import LSV.GridUnused

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped NNReal unitInterval
namespace LSV.BernsteinGrid.Block
open Arrows
variable {ι : Type*} [Fintype ι] {N : ℕ} (B : Block ι N)


def charge (i : ι) (k₀ : Node N) (κ : ℝ) (t : I) (ω : Cloud N) :=
  compensator Prod.fst (B.marks i).clock
    (fun e v ↦ B.normalized i k₀ κ e v ^ 2) (B.time t) ω

theorem unused_eq (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) (t : I) (ω : Cloud N) :
    B.unused i k₀ κ t ω = B.time t - B.s - B.charge i k₀ κ t ω := by
  unfold charge
  rw [B.projection_squared i k₀ ω (B.time_mem t).2 hκ,← B.length_integral t,
    integral_sub (integrableOn_const measure_Ioc_lt_top.ne) (B.gap_int _ _ _ _ _)]
  exact (sub_sub_cancel _ _).symm

theorem unused_meas (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) (t : I) :
    Measurable[B.historyI t] (B.unused i k₀ κ t) := by
  rw [funext (B.unused_eq i k₀ hκ t)]
  exact measurable_const.sub (((B.good_norm i k₀ hκ).squared
    (B.norm_bound i k₀ hκ)).visible_compensator measurable_fst (B.time t))

theorem unused_cont (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) (ω : Cloud N) :
    Continuous (fun t ↦ B.unused i k₀ κ t ω) := by
  simp_rw [B.unused_eq i k₀ hκ]
  exact (B.time_cont.sub continuous_const).sub
    ((((B.good_norm i k₀ hκ).squared (B.norm_bound i k₀ hκ)).continuous_compensator
    measurable_fst (B.marks i).nonatomic ω).comp B.time_cont)

def fillClock (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) : Fill.Clock B.historyI where
  C t ω := (B.unused i k₀ κ t ω).toNNReal
  past t := (B.unused_meas i k₀ hκ t).real_toNNReal
  mono ω := fun _ _ h ↦ Real.toNNReal_mono (B.unused_mono i k₀ κ ω h)
  bounded t := ⟨B.time t - B.s, fun ω ↦ by
    rw [Real.coe_toNNReal _ (B.unused_nonneg _ _ _ _ _)]
    exact B.unused_le _ _ _ _ _⟩

theorem fill_val (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) (t : I) (ω : Cloud N) :
    ((B.fillClock i k₀ hκ).C t ω : ℝ) = B.time t - B.s - B.charge i k₀ κ t ω :=
  (Real.coe_toNNReal _ (B.unused_nonneg _ _ _ _ _)).trans (B.unused_eq _ _ hκ _ _)

theorem fill_cont (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) (ω : Cloud N) :
    Continuous (fun t ↦ (B.fillClock i k₀ hκ).C t ω) :=
  continuous_real_toNNReal.comp (B.unused_cont i k₀ hκ ω)

@[simp] theorem fill_zero (i : ι) (k₀ : Node N) {κ : ℝ} (hκ : 0 < κ) (ω : Cloud N) :
    (B.fillClock i k₀ hκ).C 0 ω = 0 := by
  simp [fillClock,unused]

end LSV.BernsteinGrid.Block
