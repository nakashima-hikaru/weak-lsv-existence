module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Lemma 6.1. Equal square norms turn convergence into strong L² convergence

Only the Hilbert pairing against the limit itself is needed. For a direct
verification of the lower bound on that pairing, truncate (x+y)² at 4 y²,
then apply dominated convergence and use the parallelogram identity.
-/

noncomputable section
open MeasureTheory Filter Topology

namespace LSV.TerminalLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma lower_pair {x : ℕ → Ω → ℝ} {y : Ω → ℝ}
    (hx : ∀ n, MemLp (x n) 2 P) (hy : MemLp y 2 P)
    (ha : ∀ᵐ t ∂P, Tendsto (fun n ↦ x n t) atTop (𝓝 (y t))) :
    Tendsto (fun n ↦ ∫ t, min ((x n t + y t)^2) (4 * (y t)^2) ∂P)
      atTop (𝓝 (4 * ∫ t, (y t)^2 ∂P)) := by
  rw [← integral_const_mul]
  have hI : Integrable (fun t ↦ 4 * (y t)^2) P :=
    ((memLp_two_iff_integrable_sq hy.aestronglyMeasurable).1 hy).const_mul _
  refine tendsto_integral_of_dominated_convergence (fun t ↦ 4 * (y t)^2)
    (fun n ↦ ?_) hI (fun n ↦ ?_) ?_
  · have hp := (memLp_two_iff_integrable_sq
      ((hx n).add hy).aestronglyMeasurable).1 ((hx n).add hy)
    exact (hp.inf hI).aestronglyMeasurable
  · refine Eventually.of_forall fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (by positivity))]
    exact min_le_right _ _
  · filter_upwards [ha] with t ht
    have h := (((ht.add (tendsto_const_nhds (x := y t))).pow 2).min
      (tendsto_const_nhds (x := 4 * (y t)^2)))
    rwa [show (y t + y t)^2 = 4 * (y t)^2 by ring, min_self] at h

theorem equal_norm_L2 {x : ℕ → Ω → ℝ} {y : Ω → ℝ}
    (hx : ∀ n, MemLp (x n) 2 P) (hy : MemLp y 2 P)
    (ha : ∀ᵐ t ∂P, Tendsto (fun n ↦ x n t) atTop (𝓝 (y t)))
    (he : ∀ n, (∫ t, (x n t)^2 ∂P) = ∫ t, (y t)^2 ∂P) :
    Tendsto (fun n ↦ ∫ t, (x n t - y t)^2 ∂P) atTop (𝓝 0) := by
  have hi {v : Ω → ℝ} (hv : MemLp v 2 P) : Integrable (fun t ↦ (v t)^2) P :=
    (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).1 hv
  have ht := (lower_pair hx hy ha).const_sub (4 * ∫ t, (y t)^2 ∂P)
  rw [sub_self] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n ↦ integral_nonneg (fun _ ↦ sq_nonneg _))
  intro n
  have hp : Integrable (fun t ↦ (x n t + y t)^2) P := hi ((hx n).add hy)
  have hm : Integrable (fun t ↦ (x n t - y t)^2) P := hi ((hx n).sub hy)
  have hmin := hp.inf ((hi hy).const_mul 4)
  have hle := integral_mono hmin hp (fun t ↦ min_le_left _ _)
  have heq : (∫ t, (x n t - y t)^2 ∂P) + (∫ t, (x n t + y t)^2 ∂P) =
      4 * (∫ t, (y t)^2 ∂P) := by
    rw [← integral_add hm hp]
    have hpw : (fun t ↦ (x n t - y t)^2 + (x n t + y t)^2) =
        fun t ↦ 2 * (x n t)^2 + 2 * (y t)^2 := by funext; ring
    rw [hpw, integral_add ((hi (hx n)).const_mul _) ((hi hy).const_mul _),
      integral_const_mul, integral_const_mul, he n]
    ring
  exact le_sub_iff_add_le.2 ((add_le_add_right hle _).trans heq.le)

end LSV.TerminalLaw
