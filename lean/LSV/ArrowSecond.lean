module

public import LSV.ArrowTriangle

@[expose] public section

/-! # The centered square as a compensated reward
This treats the realized chain and normalized chain under one law using
only the actual finite arrow space. -/
noncomputable section
open MeasureTheory Set Filter
namespace LSV.Arrows
variable {E : Type} [MeasurableSpace E] {τ : E → ℝ} {Λ : Measure E}
  {G : E → Sample E → ℝ}

def second (τ : E → ℝ) (Λ : Measure E) (G : E → Sample E → ℝ)
    (e : E) (ω : Sample E) : ℝ :=
  G e ω ^ 2 + 2 * (total ω (tri τ (fun a ↦ G a ω) e) -
    ∫ a, tri τ (fun a ↦ G a ω) e a ∂Λ)

theorem second_causal (Λ : Measure E) (hG : Causal τ G) : Causal τ (second τ Λ G) := by
  intro e ω η h
  have ht : tri τ (fun a ↦ G a ω) e = tri τ (fun a ↦ G a η) e := by
    funext a
    unfold tri
    split
    · rename_i ha
      dsimp only
      rw [hG e ω η h,hG a ω η (h.mono (fun _ hh ↦ lt_trans hh ha))]
    · rfl
  unfold second
  rw [hG e ω η h,ht,h ℝ (tri τ (fun a ↦ G a η) e) (by intro a ha; simp [tri,ha])]

theorem second_stop (τ : E → ℝ) (Λ : Measure E) (G : E → Sample E → ℝ)
    (t : ℝ) : cut τ t (second τ Λ G) = second τ Λ (cut τ t G) := by
  funext e ω
  by_cases he : τ e ≤ t
  · have ht : tri τ (fun a ↦ cut τ t G a ω) e = tri τ (fun a ↦ G a ω) e := by
      funext a
      unfold tri
      split
      · rename_i ha
        simp [cut,he,ha.le.trans he]
      · rfl
    rw [cut, ite_eq_left he,second,second,ht,cut,ite_eq_left he]
  · simp [cut,he,second,tri,total]

variable [IsFiniteMeasure Λ]

theorem second_meas (hτ : Measurable τ) (Λ : Measure E) [IsFiniteMeasure Λ]
    (hm : Measurable (Function.uncurry G)) :
    Measurable (Function.uncurry (second τ Λ G)) := by
  let f (z : E × Sample E) (a : E) := tri τ (fun e ↦ G e z.2) z.1 a
  have hf : Measurable (Function.uncurry f) := by
    change Measurable (fun p : (E × Sample E) × E ↦
      if τ p.2 < τ p.1.1 then G p.1.1 p.1.2 * G p.2 p.1.2 else 0)
    exact Measurable.ite (measurableSet_lt (hτ.comp measurable_snd) (hτ.comp measurable_fst.fst))
      ((hm.comp measurable_fst).mul (hm.comp (measurable_snd.prodMk measurable_fst.snd)))
      measurable_const
  exact (hm.pow_const (2:ℕ)).add (measurable_const.mul
    ((measurable_total measurable_snd hf).sub
      (hf.stronglyMeasurable.integral_prod_right (ν:=Λ)).measurable))

omit [MeasurableSpace E] in
theorem total_bound {g : E → ℝ} {c : ℝ} (ω : Sample E) (hg : ∀ e, |g e| ≤ c) :
    |total ω g| ≤ ω.1 * c := by
  calc
    _ ≤ ∑ i : Fin ω.1, |g (ω.2 i.val)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin ω.1, c := Finset.sum_le_sum fun _ _ ↦ hg _
    _ = _ := by simp

theorem second_bound {c : ℝ} (hG : ∀ e ω, |G e ω| ≤ c) (e : E) (ω : Sample E) :
    |second τ Λ G e ω| ≤ c^2 + 2 * ((ω.1 : ℝ)*c^2 + c^2 * Λ.real univ) := by
  let g : E → ℝ := tri τ (fun a ↦ G a ω) e
  have hc (a : E) : |g a| ≤ c^2 := by
    unfold g tri
    split
    · rw [abs_mul,pow_two]
      exact mul_le_mul (hG _ ω) (hG _ ω) (abs_nonneg _) ((abs_nonneg _).trans (hG e ω))
    · simpa using sq_nonneg c
  have hi : |∫ a, g a ∂Λ| ≤ c^2 * Λ.real univ := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le_const
    exact ae_of_all _ (fun a ↦ by rw [Real.norm_eq_abs];exact hc a)
  unfold second
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hG _ _) _
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add (total_bound ω hc) hi)) (by norm_num)

variable [Nonempty E]

theorem second_good (hτ : Measurable τ) (Λ : Measure E) [IsFiniteMeasure Λ]
    (hm : Measurable (Function.uncurry G)) (hc : Causal τ G)
    {c : ℝ} (hb : ∀ e ω, |G e ω| ≤ c) : Good τ Λ (second τ Λ G) := by
  exact of_majorant (second_meas hτ Λ hm) (second_causal Λ hc)
    ((integrable_const (c^2)).add
      ((((integrable_count Λ).1.mul_const (c^2)).add
        (integrable_const (c^2 * Λ.real univ))).const_mul 2))
    (second_bound hb)

end LSV.Arrows
