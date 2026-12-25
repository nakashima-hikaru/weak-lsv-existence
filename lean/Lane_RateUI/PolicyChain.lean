module

public import Lane_RateUI.PolicyRates
public import Lane_RateUI.Extraction

@[expose] public section

/-! Realize the chain interface directly on the final policy law.
The only dynamic assertions here are the path representation, allowed
jumps, endpoint / intra-segment adaptedness and the two martingales. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.Glue LSV.BernsteinGrid LSV.BernsteinGrid.Block LSV.RateControl.Dyadic

namespace Input
open LSV.Statement
variable {d r : ℕ} {D : Data d r} {N : Factor D} {M : Market D} {C : Encoding N M}
  {R : Reference} {n : ℕ} {L : Pieces R n} {H : Type*} [MeasurableSpace H]
  {p : Pieces.Controls (Trail d r) (Trail d r) H n}
  {X : Pieces.TapeSpace (Trail d r) H n → SkorokhodD01}
  {hT : D.T = 1}


variable {ℱ : Filtration I (inferInstance : MeasurableSpace (Pieces.TapeSpace (Trail d r) H n))}

theorem Feed.policy_chain (V : Feed C) (he : p.schedule = C.schedule hT n)
    (hl : ∀ (j : Cell n) ω, (p.row j ω).2 = V.label n j (p.schedule.history j ω.1))
    (hr : ∀ j : Cell n, ∃ (κ : ℝ) (hκ : 0 < κ), p.family j = (L.segment j).rows hκ)
    (hi : ∀ (j : Cell n) k i, p.full.real {ω | p.row j ω = (k,i)} = (L.segment j).m k i)
    (hx : ∀ j : Cell n, ∀ᵐ ω ∂p.full, ∀ t ∈ Icc (boundary n j) (boundary n (j.val+1)),
      X ω t = site (degree n) (Pieces.motion p j t ω))
    (hp : ∀ k ≤ 2^(n+1), p.past k ≤ ℱ (boundary n k))
    (hm : Measurable X) (ha : ∀ t, Measurable[ℱ t] (fun ω => X ω t))
    (hj : ∀ᵐ ω ∂p.full, JumpsLE (1/(degree n:ℝ)) (X ω))
    (hmart : Martingale (L.grid.compensated X (feed (V.v ∘ Prod.fst) n)) ℱ p.full)
    (hsq : Martingale (fun t ω => (L.grid.compensated X (feed (V.v ∘ Prod.fst) n) t ω)^2 -
      clock (L.grid.a X (feed (V.v ∘ Prod.fst) n) ω) t) ℱ p.full) :
    Chain L.grid p.full ℱ X V.v Prod.fst := by
  refine ⟨L.labels,hm,ha,policy_history p V he hp,?_,hj,
    V.policy_atom he hl (Pieces.matches_of_site hr hi ?_),hmart,hsq⟩
  · filter_upwards [ae_all_iff.mpr hx] with ω hω
    intro t
    exact ⟨Pieces.motion p (which n t) t ω,(hω _ t (which_closed n t)).symm⟩
  · intro j t ht
    exact (hx j).mono (fun _ h => h t ht)

section Family
variable {A : ℕ → Type*} [∀ j, MeasurableSpace (A j)]
  {π : ∀ j, Pieces.Controls (Trail d r) (Trail d r) (A j) j}
  {F : ∀ j, Filtration I (inferInstance : MeasurableSpace (Pieces.TapeSpace (Trail d r) (A j) j))}
  {U : ∀ j, Pieces.TapeSpace (Trail d r) (A j) j → SkorokhodD01}
  {S : ∀ j, Pieces R j}

theorem Feed.policy_extract (f : Feed C) (hT : D.T = 1)
    (he : ∀ j, (π j).schedule = C.schedule hT j)
    (Hc : ∀ j, Chain (S j).grid (π j).full (F j) (U j) f.v Prod.fst)
    (hp : ∀ j, ∀ k ≤ 2^(j+1), ∀ t ≤ boundary j k,
      Measurable[(π j).past k] (fun ω => U j ω t)) :
    RateUI (fun j => (Hc j).dyn) ∧ BracketUI (fun j => (Hc j).dyn) ∧
    ∃ (ν : Joint d r) (φ : ℕ → ℕ), StrictMono φ ∧
      ContinuousLimit (fun t => R.q t) C.Q
        (fun k => jointLaw (π (φ k)).full (U (φ k)) Prod.fst) ν ∧
      Limit C ν ∧ SameInputLaw N (basis ν) (Y ν) (B ν) ∧
      IsJointBrownian (basis ν) D.T D.ρ (W D.ρ ν) (B ν) :=
  f.extract hT (fun j => policy_base (π j) (he j)) Hc
    (fun j => policy_at_grid (π j) (he j) (Hc j).path (hp j))

end Family
end Input
end LSV.RateControl
