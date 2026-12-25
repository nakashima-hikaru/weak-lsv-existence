module

public import Lane_RateUI.PlanRates

@[expose] public section

/-! All actual-policy and path hypotheses for the grid extraction, except
the two martingale identities. They can be supplied on any almost-equal
versions of the compensated price and cost. -/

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


theorem plan_known (k : ℕ) (hk : k ≤ 2^(n+1)) (t : I) (ht : t ≤ boundary n k) :
    Measurable[(𝒜).policy.past k] (fun ω => 𝒳 ω t) := by
  rw [←V.plan_past hT hQ hκ k hk]
  exact (V.plan_adapted hT hQ hκ t).mono ((ℱ).mono ht) le_rfl

theorem plan_base :
    MeasurePreserving Prod.fst (𝒜).ΩP (C.Q : Measure (Trail d r)) :=
  policy_base (𝒜).policy (hT:=hT) (n:=n) rfl

theorem plan_grid :
    (hist d r).atGrid C.Q (jointLaw (𝒜).ΩP 𝒳 Prod.fst) n :=
  policy_at_grid (𝒜).policy (hT:=hT) rfl (CloudPath.X_meas 𝒜 n) (V.plan_known hT hQ hκ)

theorem plan_chain
    (hmart : Martingale ((𝒢).compensated 𝒳 𝒱) ℱ (𝒜).ΩP)
    (hsq : Martingale (fun t ω => ((𝒢).compensated 𝒳 𝒱 t ω)^2 -
      clock ((𝒢).a 𝒳 𝒱 ω) t) ℱ (𝒜).ΩP) :
    Chain 𝒢 (𝒜).ΩP ℱ 𝒳 V.v Prod.fst :=
  V.policy_chain (L:=V.pieces hT hQ hκ) (p:=(𝒜).policy) (hT:=hT) (X:=𝒳) rfl
    (V.plan_label hT hQ hκ) (V.plan_rows hT hQ hκ) (V.plan_initial hT hQ hκ)
    (fun j => CloudPath.X_closed 𝒜 rfl (fun _ => rfl) j.isLt)
    (V.plan_in hT hQ hκ) (CloudPath.X_meas 𝒜 n) (V.plan_adapted hT hQ hκ)
    (CloudPath.X_jumps 𝒜 rfl (fun _ => rfl)) hmart hsq

theorem plan_chain_congr
    {M₀ A₀ : I → RunSpace (Trail d r) (degree n) → ℝ}
    (hmart : Martingale M₀ ℱ (𝒜).ΩP)
    (hsq : Martingale (fun t ω => (M₀ t ω)^2 - A₀ t ω) ℱ (𝒜).ΩP)
    (hM : ∀ t, M₀ t =ᵐ[(𝒜).ΩP] (𝒢).compensated 𝒳 𝒱 t)
    (hA : ∀ t, A₀ t =ᵐ[(𝒜).ΩP] fun ω => clock ((𝒢).a 𝒳 𝒱 ω) t) :
    Chain 𝒢 (𝒜).ΩP ℱ 𝒳 V.v Prod.fst := by
  refine V.plan_chain hT hQ hκ
    (hmart.congr (V.plan_compensated hT hQ hκ) hM)
    (hsq.congr (V.plan_square hT hQ hκ) (fun t => ?_))
  filter_upwards [hM t,hA t] with ω h₁ h₂
  exact congrArg₂ (· - ·) (congrArg (· ^ 2) h₁) h₂

end Feed
end Input
end LSV.RateControl
