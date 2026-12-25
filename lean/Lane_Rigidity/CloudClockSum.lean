/-
Sections 6–7. Telescoping on the closed cells. The same statement handles
the path increments, compensators and integrated conditional variances.
-/
module

public import Lane_Rigidity.CloudRealized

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

omit [MeasurableSingletonClass ι] in
theorem edge_sum (hedge : ∀ i, A.edge i = (boundary n i : ℝ))
    (F : ℕ → ℝ → ℝ) (g : I → ℝ)
    (hF : ∀ i < 2^(n+1), ∀ u ∈ Icc (boundary n i) (boundary n (i+1)),
      F i u = g u - g (boundary n i)) (t : I) :
    (∑ i ∈ Finset.range (2^(n+1)), if A.edge i < (t:ℝ)
      then F i (min (t:ℝ) (A.edge (i+1))) else 0) = g t - g 0 := by
  let G : ℕ → ℝ := fun j => g (min t (boundary n j))
  have hs : g t - g 0 = ∑ i ∈ Finset.range (2^(n+1)), (G (i+1)-G i) := by
    rw [Finset.sum_range_sub]
    simp only [G, terminal_boundary, zero_boundary, min_eq_left (show t ≤ 1 from t.property.2),
      min_eq_right (show 0 ≤ t from t.property.1)]
  rw [hs]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hm : boundary n i ≤ boundary n (i+1) := by
    change (boundary n i:ℝ) ≤ (boundary n (i+1):ℝ)
    rw [← hedge, ← hedge]
    exact A.mono i.le_succ
  rw [hedge i, hedge (i+1)]
  by_cases ht : (boundary n i:ℝ) < t
  · rw [ite_eq_left ht]
    have hle : boundary n i ≤ t := ht.le
    change F i ((min t (boundary n (i+1)) : I) : ℝ) =
      g (min t (boundary n (i+1))) - g (min t (boundary n i))
    rw [min_eq_right hle]
    exact hF i (Finset.mem_range.mp hi) _ ⟨le_min hle hm, min_le_right _ _⟩
  · have hle : t ≤ boundary n i := le_of_not_gt ht
    rw [ite_eq_right ht]
    simp only [G, min_eq_left hle, min_eq_left (hle.trans hm), sub_self]

theorem edge_clock {f h : ℝ → ℝ} {u : I}
    (hi : IntegrableOn f (Ioc 0 1))
    (hfh : ∀ᵐ x ∂volume.restrict (Ioc (s:ℝ) (t:ℝ)), f x = h x)
    (hu : u ∈ Icc s t) :
    (∫ x in Ioc (s:ℝ) (u:ℝ), h x) = clock f u - clock f s := by
  rw [clock_sub hu.1 hi]
  exact (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc_right (show (u:ℝ) ≤ t from hu.2)) hfh)).symm

end LSV.CloudPath
