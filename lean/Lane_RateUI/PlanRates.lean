module

public import Lane_RateUI.GridPlan
public import Lane_RateUI.ClockAdapted
public import Lane_Rigidity.CloudRealized

@[expose] public section

/-! The exact uncompleted delayed filtration on the realized chain.
The dyadic endpoints have exactly the tape past, and both time
integrals are measurable even on exceptional sample paths. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.Glue LSV.BernsteinGrid LSV.BernsteinGrid.Block LSV.RateControl.Dyadic

namespace Input
open LSV.Statement

namespace Feed

variable {d r : ℕ} {D : Data d r} {N : Factor D} {M : Market D} {C : Encoding N M}
  {R : Reference} {n : ℕ} {κ : ℝ} (V : Feed C)
  (hT : D.T = 1) (hQ : BernsteinGrid.Input R.q R.L 1 (degree n)) (hκ : 0 < κ)


local notation "𝒜" => (plan V hT hQ hκ)
local notation "𝒢" => Pieces.grid (pieces V hT hQ hκ)
local notation "𝒳" => CloudPath.X 𝒜 n
local notation "𝒱" => (feed (V.v ∘ Prod.fst) n)
local notation "ℱ" => Policy.delayed (Plan.policy 𝒜) (boundary n)

theorem plan_past (k : ℕ) (hk : k ≤ 2^(n+1)) :
    ℱ (boundary n k) = (𝒜).policy.past k := by
  apply (𝒜).policy.exact_grid _ hk
  intro i j hij hj
  have hi : i < 2^(n+1) := hij.trans_le hj
  exact (boundary_step_lt ⟨i,hi⟩).trans_le (boundary_mono n hij)

theorem plan_in (k : ℕ) (hk : k ≤ 2^(n+1)) :
    (𝒜).policy.past k ≤ ℱ (boundary n k) :=
  (𝒜).policy.past_in _ hk le_rfl

theorem plan_adapted (t : I) :
    Measurable[ℱ t] (fun ω => 𝒳 ω t) :=
  CloudPath.X_adapted 𝒜 rfl (fun _ => rfl) t

theorem plan_pred : IsStronglyPredictable ℱ 𝒱 :=
  V.policy_pred (p:=(𝒜).policy) (hT:=hT) rfl (V.plan_in hT hQ hκ)

theorem plan_int :
    Integrable (Function.uncurry ((𝒢).d 𝒳 𝒱)) (rateLaw (𝒜).ΩP) ∧
    Integrable (Function.uncurry ((𝒢).a 𝒳 𝒱)) (rateLaw (𝒜).ΩP) :=
  V.policy_int (V.pieces hT hQ hκ) (p:=(𝒜).policy) (hT:=hT) rfl
    (V.plan_in hT hQ hκ) (V.plan_adapted hT hQ hκ)

theorem plan_clocks (t : I) :
    Measurable[ℱ t] (fun ω => clock ((𝒢).d 𝒳 𝒱 ω) t) ∧
    Measurable[ℱ t] (fun ω => clock ((𝒢).a 𝒳 𝒱 ω) t) :=
  (𝒢).clocks (V.plan_adapted hT hQ hκ) (V.plan_pred hT hQ hκ) t

theorem plan_compensated : StronglyAdapted ℱ ((𝒢).compensated 𝒳 𝒱) :=
  (𝒢).comp_adapted (V.plan_adapted hT hQ hκ) (V.plan_pred hT hQ hκ)

theorem plan_square : StronglyAdapted ℱ (fun t ω =>
    ((𝒢).compensated 𝒳 𝒱 t ω)^2 - clock ((𝒢).a 𝒳 𝒱 ω) t) :=
  (𝒢).square_adapted (V.plan_adapted hT hQ hκ) (V.plan_pred hT hQ hκ)

theorem plan_rates (j : Cell n) :
    ∀ᵐ ω ∂(𝒜).ΩP, ∀ᵐ t ∂volume.restrict (Ioc ((𝒜).block j).s ((𝒜).block j).b),
      (𝒢).d 𝒳 𝒱 ω t =
        ((𝒜).block j).speed (preNode ((𝒜).policy.row j ω).1 (ω.2.2 j).1 t) ((𝒜).policy.row j ω).2 t ∧
      (𝒢).a 𝒳 𝒱 ω t =
        ((𝒜).block j).variance ((𝒜).policy.row j ω).2 ((𝒜).policy.row j ω).1 (ω.2.2 j).1 t :=
  V.policy_rates (L:=V.pieces hT hQ hκ) (p:=(𝒜).policy) (hT:=hT) (X:=𝒳) rfl j
    (V.plan_label hT hQ hκ j) (CloudPath.X_closed 𝒜 rfl (fun _ => rfl) j.isLt)

end Feed
end Input
end LSV.RateControl
