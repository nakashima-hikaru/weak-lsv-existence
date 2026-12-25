/-
Last assertion of Theorem 1.1. Constant expectation characterizes
the martingale among the nonnegative exponentials that are already known
to be supermartingales. The two filtrations need not agree.
-/
module

public import LSV.Statement
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace LSV.Statement

def ForwardSuper (S : Basis) (T : ℝ) (X : Proc S ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, Integrable (fun ω => Real.exp (X t ω)) S.P) ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∀ E : Set S.Ω, MeasurableSet[S.F s] E →
        (∫ ω in E, Real.exp (X t ω) ∂S.P) ≤ ∫ ω in E, Real.exp (X s ω) ∂S.P

def SameMean (S : Basis) (T : ℝ) (X : Proc S ℝ) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
    (∫ ω, Real.exp (X s ω) ∂S.P) = ∫ ω, Real.exp (X t ω) ∂S.P

variable {S R : Basis} {T : ℝ} {X : Proc S ℝ} {Y : Proc R ℝ}

theorem mean_criterion (h : ForwardSuper S T X) :
    ForwardMartingale S T X ↔ SameMean S T X := by
  constructor
  · intro h₁ s t hs hst ht
    simpa using h₁.2 s t hs hst ht univ MeasurableSet.univ
  · intro h₁
    refine ⟨h.1,?_⟩
    intro s t hs hst ht E he
    have hm : MeasurableSet E := S.F.le s E he
    have hi := integral_add_compl hm (h.1 s ⟨hs,hst.trans ht⟩)
    have hj := integral_add_compl hm (h.1 t ⟨hs.trans hst,ht⟩)
    have hc := h.2 s t hs hst ht Eᶜ he.compl
    exact le_antisymm (by linarith [h₁ s t hs hst ht]) (h.2 s t hs hst ht E he)

theorem mean_by_law {t : ℝ} (hX : Measurable (X t)) (hY : Measurable (Y t))
    (he : S.P.map (X t) = R.P.map (Y t)) :
    (∫ ω, Real.exp (X t ω) ∂S.P) = ∫ ω, Real.exp (Y t ω) ∂R.P := by
  rw [← integral_map hX.aemeasurable Real.continuous_exp.aestronglyMeasurable,he,
    integral_map hY.aemeasurable Real.continuous_exp.aestronglyMeasurable]

theorem martingale_iff {x₀ y₀ : ℝ} (hX : Paths S T X x₀) (hY : Paths R T Y y₀)
    (hx : ForwardSuper S T X) (hy : ForwardSuper R T Y)
    (he : ∀ t ∈ Icc 0 T, S.P.map (X t) = R.P.map (Y t)) :
    ForwardMartingale S T X ↔ ForwardMartingale R T Y := by
  rw [mean_criterion hx,mean_criterion hy]
  have hh (t : ℝ) (ht : t ∈ Icc 0 T) := mean_by_law
    ((hX.adapted t ht).mono (S.F.le t) le_rfl)
    ((hY.adapted t ht).mono (R.F.le t) le_rfl) (he t ht)
  constructor
  · intro h s t hs hst ht
    rw [← hh s ⟨hs,hst.trans ht⟩,← hh t ⟨hs.trans hst,ht⟩]
    exact h s t hs hst ht
  · intro h s t hs hst ht
    rw [hh s ⟨hs,hst.trans ht⟩,hh t ⟨hs.trans hst,ht⟩]
    exact h s t hs hst ht

end LSV.Statement
