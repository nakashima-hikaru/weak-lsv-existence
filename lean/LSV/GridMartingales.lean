module

public import LSV.GridPaste
public import Lane_Rigidity.CloudClock
public import Lane_RateUI.PlanChain
public import Lane_Flux.PlanPrices

@[expose] public section

/-! §6–7. Obtain both martingale identities on the actual filtration used
for the convergence argument, without assuming a realization or a bracket. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set LSV.Statement
open scoped ENNReal unitInterval
namespace LSV.BernsteinGrid
open LSV.Identification LSV.Glue LSV.RateControl LSV.RateControl.Dyadic LSV.RateControl.Input
variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
    {C : Encoding N M}

theorem plan_martingales (hT : D.T = 1) (f : Feed C) (n : ℕ) :
    PlanMarts hT f n := by
  let A := planAt hT f n
  have hs (i j : ℕ) (hij : i < j) (hj : j ≤ A.schedule.steps) : boundary n i < boundary n j :=
    (boundary_step_lt (n:=n) ⟨i,hij.trans_le hj⟩).trans_le (boundary_mono n hij)
  have h := A.pasted_square (boundary n) (fun _ ↦ rfl) hs
  have hi := f.plan_int (R:=unitReference M hT) hT (planInput M hT n) (cutoff_pos n)
  have he := CloudPath.X_clocks A (n:=n) rfl (fun _ ↦ rfl) hi.1 hi.2
    (fun l hl ↦ f.plan_rates (R:=unitReference M hT) hT (planInput M hT n) (cutoff_pos n) ⟨l,hl⟩)
  constructor
  · refine h.mart.congr (f.plan_compensated (R:=unitReference M hT) hT (planInput M hT n)
      (cutoff_pos n)) ?_
    intro t
    filter_upwards [he] with ω hω
    exact (hω t).1
  · refine h.bracket.congr (f.plan_square (R:=unitReference M hT) hT (planInput M hT n)
      (cutoff_pos n)) ?_
    intro t
    filter_upwards [he] with ω hω
    exact congrArg₂ (· - ·) (congrArg (· ^ 2) (hω t).1) (hω t).2

end LSV.BernsteinGrid
