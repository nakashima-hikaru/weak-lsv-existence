module

public import LSV.GridClock

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped NNReal unitInterval
namespace LSV.BernsteinGrid.Block
open Arrows
variable {ι : Type*} [Fintype ι] {N : ℕ} (B : Block ι N)

/-! # The two compensated jump sums in one row -/

def Mrow (i : ι) (k₀ : Node N) :=
  paid Prod.fst (B.marks i).clock (spot k₀)

def Hrow (i : ι) (k₀ : Node N) (κ : ℝ) :=
  paid Prod.fst (B.marks i).clock (B.normalized i k₀ κ)

def cost (i : ι) (k₀ : Node N) :=
  compensator Prod.fst (B.marks i).clock (fun e v ↦ spot k₀ e v ^ 2)

theorem cost_int (i : ι) (k₀ : Node N) (t : ℝ) :
    Integrable (B.cost i k₀ t) (B.law i) :=
  (((B.good_spot i k₀).squared (spot_bound k₀)).stop measurable_fst t).joint.integral_prod_left

theorem cost_eq (i : ι) (k₀ : Node N) (ω : Cloud N) {t : ℝ} (ht : t ≤ B.b) :
    B.cost i k₀ t ω = ∫ u in Ioc B.s t, B.variance i k₀ ω u :=
  B.bracket_projection i k₀ ω ht

theorem Mrow_eq (i : ι) (k₀ : Node N) {ω : Cloud N} (hω : DistinctTimes Prod.fst ω)
    {t : ℝ} (ht : t ≤ B.b) :
    B.Mrow i k₀ t ω = site N (atNode k₀ ω t) - site N k₀ +
      ∫ u in Ioc B.s t, B.speed (preNode k₀ ω u) i u := by
  have hp : site N (atNode k₀ ω t) = site N k₀ + through Prod.fst ω t (fun e ↦ spot k₀ e ω) :=
    obs_jump k₀ (fun k ↦ site N k) ω hω t
  change through Prod.fst ω t (fun e ↦ spot k₀ e ω) -
    compensator Prod.fst (B.marks i).clock (spot k₀) t ω = _
  rw [hp,B.spot_projection i k₀ ω ht]
  ring

theorem Mrow_mart (i : ι) (k₀ : Node N) :
    Martingale (B.Mrow i k₀) (history Prod.fst) (B.law i) :=
  (B.good_spot i k₀).martingale measurable_fst

theorem Mrow_bracket (i : ι) (k₀ : Node N) :
    Martingale (fun t ω ↦ (B.Mrow i k₀ t ω)^2 - B.cost i k₀ t ω)
      (history Prod.fst) (B.law i) :=
  (B.good_spot i k₀).martingale_squared measurable_fst (B.marks i).nonatomic
    (spot_bound k₀)

theorem Mrow_sq_int (i : ι) (k₀ : Node N) (t : ℝ) :
    Integrable (fun ω ↦ (B.Mrow i k₀ t ω)^2) (B.law i) := by
  exact (((B.Mrow_bracket i k₀).integrable t).add (B.cost_int i k₀ t)).congr
    (ae_of_all _ fun _ ↦ sub_add_cancel _ _)

theorem Mrow_start (i : ι) (k₀ : Node N) : ∀ᵐ ω ∂B.law i, B.Mrow i k₀ B.s ω = 0 := by
  filter_upwards [B.no_ties i,B.begin_node i k₀] with ω hω hk
  simp [B.Mrow_eq i k₀ hω B.le,hk]

theorem Hrow_start (i : ι) (k₀ : Node N) (κ : ℝ) :
    ∀ᵐ ω ∂B.law i, B.Hrow i k₀ κ B.s ω = 0 := by
  have h0 : ∀ᵐ e ∂(B.marks i).clock, B.s < e.1 := (B.marks i).inside.mono fun _ h ↦ h.1
  filter_upwards [sample_all (B.marks i).clock
    (measurableSet_lt measurable_const measurable_fst) h0] with ω hω
  have hz : (∫ e, cut Prod.fst B.s (B.normalized i k₀ κ) e ω ∂(B.marks i).clock) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with e he
    exact ite_eq_right he.not_ge
  unfold Hrow paid comp total
  rw [hz,sub_zero]
  exact Finset.sum_eq_zero (fun j _ ↦ ite_eq_right (hω j).not_ge)

end LSV.BernsteinGrid.Block
