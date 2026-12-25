/-
§8, (denomApprox), with the actual prelimit Bernstein rows and
the two §5 grid outputs (fluxdensities), (gridconv).
-/
module

public import Lane_Rigidity.BernsteinNodes

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.RigidityGrid
open BernsteinGrid RateControl Young

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
  {R : Reference} {N : ℕ} {U A : E × ℝ → ℝ} {m c : ST → ℝ} {δ : ℝ}

theorem denom_node (hN : 0 < N) (hrow : R.Rows P N U A)
    (hU : Measurable U) (hA : Integrable A (P.prod dt₁))
    (hh : Integrable (hGrid N R.L) (spreadRect 1))
    (hδ : 0 < δ) (hm : Measurable m) (hf : Cellwise N m)
    (hc : Measurable c) (hb : ∀ x, 0 ≤ c x ∧ c x ≤ 1 / δ) :
    (∫ w, A w * |clippedInv δ (m (w.2,U w)) - c (w.2,U w)| ∂P.prod dt₁) =
      ∫ x, hGrid N R.L x * |clippedInv δ (m x) - c (nodeAt N x)| ∂spreadRect 1 := by
  let f : ST → ℝ := fun z => |clippedInv δ (m z) - c z|
  have hfm : Measurable f := absdiff_meas ((clippedInv_continuous hδ).measurable.comp hm) hc
  have hfb : ∀ z, |f z| ≤ 1 / δ := by
    intro z
    unfold f
    rw [abs_abs]
    exact abs_sub_le_window ⟨(clippedInv_bounds hδ _).1.le,(clippedInv_bounds hδ _).2⟩ (hb _)
  refine (exact_node_test hN hrow hU hA hh hfm hfb).trans ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  rcases z with ⟨t,y⟩
  change hGrid N R.L (t,y) * f (nodeAt N (t,y)) =
    hGrid N R.L (t,y) * |clippedInv δ (m (t,y)) - c (nodeAt N (t,y))|
  by_cases h : ∃ k ≤ N, y ∈ cell N k
  · obtain ⟨k,hk,hy⟩ := h
    rw [nodeAt_cell hk hy,hf t k hk y hy]
  · push Not at h
    simp only [hGrid,steps_zero _ h,zero_mul]

section Limits

variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
  {p : (i : ℕ) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (p i)]
  {u a : (i : ℕ) → Ω i × ℝ → ℝ} {n : ℕ → ℕ}
  {μ : Measure ST} [IsFiniteMeasure μ] {α H₀ g : ST → ℝ} {mj : ℕ → ST → ℝ}

/-- The occupation law may have a singular part. The only support
information needed is the given support of the prescribed q. -/
theorem denomApprox_from_gridconv
    (hN : ∀ j, 0 < n j) (hn : Tendsto n atTop atTop)
    (hrow : ∀ j, R.Rows (p j) (n j) (u j) (a j))
    (hU : ∀ j, Measurable (u j)) (hA : ∀ j, Integrable (a j) ((p j).prod dt₁))
    (hq : μ = R.law.withDensity (fun x => ENNReal.ofReal (α x)))
    (he : μ = (spreadRect 1).withDensity (fun x => ENNReal.ofReal (H₀ x)))
    (hH : Integrable H₀ (spreadRect 1)) (h₀ : ∀ᵐ x ∂spreadRect 1, 0 ≤ H₀ x)
    (hh : ∀ j, Integrable (hGrid (n j) R.L) (spreadRect 1))
    (ht : Tendsto (fun j => ∫ x, |hGrid (n j) R.L x - H₀ x| ∂spreadRect 1) atTop (𝓝 0))
    (hδ : 0 < δ) (hm : ∀ j, Measurable (mj j)) (hf : ∀ j, Cellwise (n j) (mj j))
    (hl : TendstoInMeasure μ mj atTop g)
    (hc : Continuous c) (hb : ∀ x, 0 ≤ c x ∧ c x ≤ 1 / δ) :
    Tendsto (fun j => ∫ w, a j w * |clippedInv δ (mj j (w.2,u j w)) - c (w.2,u j w)|
      ∂(p j).prod dt₁) atTop (𝓝 (∫ x, |clippedInv δ (g x) - c x| ∂μ)) := by
  have hsup : ∀ᵐ x ∂μ, x.2 ∈ Ioo (0:ℝ) 1 := by
    rw [hq]
    exact (withDensity_absolutelyContinuous _ _).ae_le (occ_support R.hq R.support)
  have hs : ∀ᵐ x ∂μ, Tendsto (fun j => nodeAt (n j) x) atTop (𝓝 x) :=
    hsup.mono fun _ hx => (nodeAt_tendsto (Ioo_subset_Icc_self hx)).comp hn
  apply (node_weight_limit hδ hH h₀ he hh ht hm (fun _ => nodeAt_meas _) hs hc hb hl).congr
  intro j
  exact (denom_node (hN j) (hrow j) (hU j) (hA j) (hh j)
    hδ (hm j) (hf j) hc.measurable hb).symm

end Limits
end LSV.RigidityGrid
