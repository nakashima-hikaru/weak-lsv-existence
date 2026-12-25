module

public import Lane_Flux.ReferenceFP
public import Lane_RateUI.Reference

@[expose] public section

/-!
# §2 → §7. A unit-horizon reference from the actual market
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
namespace LSV.BernsteinGrid

variable {d r : ℕ} {D : Data d r}

def unitReference (M : Market D) (h : D.T = 1) : LSV.RateControl.Reference where
  q := marketQ M
  w := marketWgt D
  hq := marketQ_meas M
  support := fun t _ ↦ marketQ_support M t
  meas := marketWgt_meas D
  nn := marketWgt_nn D
  int := by rw [← h]; exact (wint M).1

theorem unitReference_fp (M : Market D) (h : D.T = 1) :
    WeakFP 1 (unitReference M h).q (unitReference M h).L := by
  change WeakFP 1 (marketQ M) (marketL M)
  rw [← h]
  exact referenceFP M

end LSV.BernsteinGrid
