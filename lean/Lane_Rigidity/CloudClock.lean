/-
Sections 6–7. A single full-measure event on which, simultaneously at every
unit time, the sum of actual block martingales and of their compensators
read as the stochastic path with drift restored and its bracket clock.
-/
module

public import Lane_Rigidity.CloudClockSum

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped unitInterval ENNReal

namespace LSV.CloudPath
open BernsteinGrid Arrows GridStop RateControl.Dyadic

variable {N n l : ℕ} {s t : I} {Ω : Type*}

open Glue RateControl

variable {Z E ι : Type} [MeasurableSpace Z] [MeasurableSpace E]
  [MeasurableSpace ι] [Fintype ι] [MeasurableSingletonClass ι]
  (A : Plan Z E ι N)

open Block

theorem closed_clock (hedge : ∀ i, A.edge i = (boundary n i : ℝ))
    {f h : ℝ → ℝ} {u : I}
    (hi : IntegrableOn f (Ioc 0 1))
    (hfh : ∀ᵐ x ∂volume.restrict (Ioc (A.edge l) (A.edge (l+1))), f x = h x)
    (hu : u ∈ Icc (boundary n l) (boundary n (l+1))) :
    (∫ x in Ioc (A.block l).s (u:ℝ), h x) = clock f u - clock f (boundary n l) := by
  change (∫ x in Ioc (A.edge l) (u:ℝ), h x) = _
  rw [hedge l]
  rw [hedge l, hedge (l+1)] at hfh
  exact edge_clock hi hfh hu

theorem X_clocks (hstep : A.schedule.steps = 2^(n+1))
    (hedge : ∀ i, A.edge i = (boundary n i : ℝ))
    {d a : RunSpace Z N → ℝ → ℝ}
    (hd : Integrable (Function.uncurry d) (rateLaw A.ΩP))
    (ha : Integrable (Function.uncurry a) (rateLaw A.ΩP))
    (hmatch : ∀ l < 2^(n+1), ∀ᵐ ω ∂A.ΩP,
      ∀ᵐ u ∂volume.restrict (Ioc (A.edge l) (A.edge (l+1))),
        d ω u = (A.block l).speed (preNode (A.policy.row l ω).1 (ω.2.2 l).1 u)
          (A.policy.row l ω).2 u ∧
        a ω u = (A.block l).variance (A.policy.row l ω).2 (A.policy.row l ω).1
          (ω.2.2 l).1 u) :
    ∀ᵐ ω ∂A.ΩP, ∀ t : I,
      (∑ l ∈ Finset.range (2^(n+1)), if A.edge l < (t:ℝ)
        then (A.block l).Mrow (A.policy.row l ω).2 (A.policy.row l ω).1
          (min (t:ℝ) (A.edge (l+1))) (ω.2.2 l).1 else 0)
          = X A n ω t - X A n ω 0 + clock (d ω) t ∧
      (∑ l ∈ Finset.range (2^(n+1)), if A.edge l < (t:ℝ)
        then (A.block l).cost (A.policy.row l ω).2 (A.policy.row l ω).1
          (min (t:ℝ) (A.edge (l+1))) (ω.2.2 l).1 else 0)
          = clock (a ω) t := by

  unfold rateLaw at hd ha
  have hda : ∀ᵐ ω ∂A.ΩP, IntegrableOn (d ω) (Ioc 0 1) := hd.prod_right_ae
  have haa : ∀ᵐ ω ∂A.ΩP, IntegrableOn (a ω) (Ioc 0 1) := ha.prod_right_ae
  have hm := ae_all_iff.mpr (fun j : Fin (2^(n+1)) => hmatch j j.isLt)
  have hx := ae_all_iff.mpr (fun j : Fin (2^(n+1)) => X_closed A hstep hedge j.isLt)
  have hz := ae_all_iff.mpr (fun j : Fin (2^(n+1)) => X_distinct A hstep j.isLt)
  filter_upwards [hda,haa,hm,hx,hz] with ω hdω haω hmω hxω hzω
  have hstop : ∀ l, ∀ u ∈ Icc (boundary n l) (boundary n (l+1)),
      (u:ℝ) ≤ (A.block l).b := by
    intro l u hu
    change (u:ℝ) ≤ A.edge (l+1)
    rw [hedge]
    exact hu.2
  intro t
  constructor
  · let F (l : ℕ) (u : ℝ) := (A.block l).Mrow (A.policy.row l ω).2
      (A.policy.row l ω).1 u (ω.2.2 l).1
    let g : I → ℝ := fun u => X A n ω u + clock (d ω) u
    have hF : ∀ l < 2^(n+1), ∀ u ∈ Icc (boundary n l) (boundary n (l+1)),
        F l u = g u - g (boundary n l) := by
      intro l hl u hu
      have hd' := (hmω ⟨l,hl⟩).mono (fun _ h => h.1)
      dsimp only [F,g]
      rw [(A.block l).Mrow_eq _ _ (ω:=(ω.2.2 l).1) (hzω ⟨l,hl⟩) (hstop l u hu),
        closed_clock A hedge hdω hd' hu,hxω ⟨l,hl⟩ u hu,X_boundary A hl.le ω]
      ring
    have hd0 : clock (d ω) 0 = 0 := by simp [clock]
    exact (edge_sum A hedge F g hF t).trans (by dsimp only [g]; rw [hd0]; ring)
  · let F (l : ℕ) (u : ℝ) := (A.block l).cost (A.policy.row l ω).2
      (A.policy.row l ω).1 u (ω.2.2 l).1
    have hF : ∀ l < 2^(n+1), ∀ u ∈ Icc (boundary n l) (boundary n (l+1)),
        F l u = clock (a ω) u - clock (a ω) (boundary n l) := by
      intro l hl u hu
      have ha' := (hmω ⟨l,hl⟩).mono (fun _ h => h.2)
      dsimp only [F]
      rw [(A.block l).cost_eq _ _ _ (hstop l u hu)]
      exact closed_clock A hedge haω ha' hu
    have ha0 : clock (a ω) 0 = 0 := by simp [clock]
    exact (edge_sum A hedge F (clock (a ω)) hF t).trans (by rw [ha0,sub_zero])

end LSV.CloudPath
