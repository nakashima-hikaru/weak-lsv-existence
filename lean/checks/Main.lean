module

import all LSV.MainTheorem
import LSV.ContinuousCorollary
import LSV.OriginalForm

/-!
This check targets the original definitions. There is no input for the
finite martingales, tightness, disintegration, SDE representation or
solvability on [0,1]. It is not sufficient merely to verify that the
proposition `Theorem1_1` is well-formed.
-/

open LSV.Statement

example : ∀ (d r : ℕ) (D : Data d r) (M : Market D) (N : Factor D),
    A1 M N → A2 M N → Nonempty (Coupling M N) :=
  LSV.Statement.theorem1_1

#print LSV.Statement.Theorem1_1
#print LSV.Statement.theorem1_1
#print axioms LSV.Statement.theorem1_1
#print axioms LSV.Statement.corollary_1_2

#print axioms LSV.Identification.usual_weak_existence
#print axioms LSV.Statement.paper_form
