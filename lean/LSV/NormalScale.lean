module

public import LSV.NormalOneSegment

@[expose] public section

/-!
# §6. The quantitative choice Nⱼ = 2^(2j), κⱼ = 1/Nⱼ

The bound on jumps of the time- and space-rescaled martingale tends
to zero. No global lower bound on the original speed is used.
-/
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped unitInterval
universe u
namespace LSV.NormalStep

def width (T : ℝ) (j : ℕ) := T / (2^j : ℝ)
def cap (T : ℝ) (j : ℕ) := h (2*j) / √(h (2*j) * width T j)

lemma width_pos {T : ℝ} (hT : 0 < T) (j : ℕ) : 0 < width T j := by
  unfold width
  positivity

lemma cap_pos {T : ℝ} (hT : 0 < T) (j : ℕ) : 0 < cap T j :=
  div_pos (h_pos _) (Real.sqrt_pos.mpr (mul_pos (h_pos _) (width_pos hT _)))

lemma cap_formula {T : ℝ} (hT : 0 < T) (j : ℕ) :
    cap T j = √(h j / T) := by
  have hp := h_pos (2*j)
  have hw := width_pos hT j
  have hs : cap T j ^ 2 = h j / T := by
    rw [cap, div_pow, Real.sq_sqrt (mul_pos hp hw).le]
    have hh : h (2*j) = h j ^ 2 := by
      simp [h, size, mul_comm 2 j, pow_mul]
    rw [hh]
    simp only [h, size, Nat.cast_pow, Nat.cast_ofNat, width]
    field_simp
  rw [← hs, Real.sqrt_sq (cap_pos hT j).le]

lemma cap_zero {T : ℝ} (hT : 0 < T) : Tendsto (cap T) atTop (𝓝 0) := by
  have he := (h_zero.div_const T).sqrt
  rw [zero_div, Real.sqrt_zero] at he
  exact he.congr (fun j ↦ (cap_formula hT j).symm)

theorem grid_uniform {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
      [IsProbabilityMeasure P] {K : I → Ω → ℝ} {ℱ : Filtration I m}
      (J : SmallJumps K ℱ P (cap T j)), TerminalLaw.cost J.law < ε := by
  obtain ⟨δ,hδ,hδ'⟩ := uniform_normal.{u} hε
  filter_upwards [(cap_zero hT).eventually (gt_mem_nhds hδ)] with j hj
  exact hδ' _ (cap_pos hT j) hj

end LSV.NormalStep
