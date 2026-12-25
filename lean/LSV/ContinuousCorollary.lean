module

public import LSV.MainTheorem
public import LSV.PathLaw

@[expose] public section

open Set
namespace LSV.Statement

/-- Corollary 1.2: pointwise positivity and continuity of G on [0,T] suffice. -/
theorem corollary_1_2 {d r : ℕ} {D : Data d r} (M : Market D) (N : Factor D)
    (hp : ∀ t ∈ Icc 0 D.T, ∀ y, 0 < D.G (t,y))
    (hc : ContinuousOn D.G ((Icc 0 D.T) ×ˢ (univ : Set (Vec d)))) :
    Nonempty (Coupling M N) :=
  corollary_1_2_of_main theorem1_1 M N hp hc

end LSV.Statement
