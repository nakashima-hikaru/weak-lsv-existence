/-
§8. Exact reference-flux identity on the actual Bernstein cells.
Both endpoint cells are included at full length on the extended
spatial rectangle. No convergence statement for qGrid is required.
-/
module

public import Lane_Rigidity.NodeTransfer
public import Lane_RateUI.Reference
public import Lane_Flux.CellEnergy
public import Lane_Flux.StrongL1

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.RigidityGrid
open BernsteinGrid RateControl Young

/-- Round only the spatial coordinate. Outside the cells the
prelimit density vanishes, so the value zero there is immaterial. -/
def nodeAt (N : ℕ) (z : ST) : ST := (z.1,steps N (site N) z.2)

theorem nodeAt_meas (N : ℕ) : Measurable (nodeAt N) :=
  measurable_fst.prodMk ((steps_meas _ _).comp measurable_snd)

theorem nodeAt_cell {N k : ℕ} (hk : k ≤ N) {y : ℝ} (hy : y ∈ cell N k) (t : ℝ) :
    nodeAt N (t,y) = (t,site N k) := Prod.ext rfl (steps_eq _ hk hy)

theorem nodeAt_tendsto {z : ST} (hz : z.2 ∈ Icc (0:ℝ) 1) :
    Tendsto (fun N => nodeAt N z) atTop (𝓝 z) := by
  have ht : Tendsto (fun N => steps N (site N) z.2) atTop (𝓝 z.2) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ tendsto_mesh_half
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    obtain ⟨k,hk,h⟩ := cell_cover hN hz
    rw [dist_comm, Real.dist_eq, steps_eq _ hk h]
    exact cell_near h
  exact (tendsto_const_nhds (x := z.1)).prodMk_nhds ht

/-- Spatial constancy on cells, with *arbitrary* time dependence. -/
def Cellwise (N : ℕ) (f : ST → ℝ) : Prop :=
  ∀ (t : ℝ) (k : ℕ), k ≤ N → ∀ y ∈ cell N k, f (t,y) = f (t,site N k)

theorem spread_cellwise {N : ℕ} (hN : 0 < N) (v : ℝ → ℕ → ℝ) :
    Cellwise N (fun z => steps N (v z.1) z.2) := by
  intro t k hk y hy
  have hp : (0:ℝ) < (N:ℝ)⁻¹/2 := by positivity
  have hsite : site N k ∈ cell N k :=
    ⟨sub_le_self _ hp.le, lt_add_of_pos_right _ hp⟩
  exact (steps_eq _ hk hy).trans (steps_eq _ hk hsite).symm

theorem cells_test (L : ℝ → Measure ℝ) {N : ℕ} (hN : 0 < N)
    (f : ST → ℝ) (t : ℝ) :
    (∫ y, hGrid N L (t,y) * f (nodeAt N (t,y)) ∂spreadVol) =
      ∑ k : Node N, ((N:ℝ)⁻¹ * H (L t) N k) * f (t,site N k) := by
  have he (y : ℝ) :
      hGrid N L (t,y) * f (nodeAt N (t,y)) =
        steps N (fun k => H (L t) N k * f (t,site N k)) y := by
    by_cases h : ∃ k ≤ N, y ∈ cell N k
    · obtain ⟨k,hk,hy⟩ := h
      rw [nodeAt_cell hk hy]
      rw [hGrid,steps_eq _ hk hy,steps_eq _ hk hy]
    · push Not at h
      simp only [hGrid,steps_zero _ h,zero_mul]
  simp_rw [he]
  rw [steps_integral hN]
  simpa only [mul_assoc] using
    (Fin.sum_univ_eq_sum_range
      (fun k => ((N:ℝ)⁻¹ * H (L t) N k) * f (t,site N k)) (N+1)).symm

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
  {R : Reference} {N : ℕ} {U A : E × ℝ → ℝ} {C : ℝ} {f : ST → ℝ}

theorem exact_node_test (hN : 0 < N) (hrow : R.Rows P N U A)
    (hU : Measurable U) (hA : Integrable A (P.prod dt₁))
    (hh : Integrable (hGrid N R.L) (spreadRect 1))
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) :
    (∫ w, A w * f (w.2,U w) ∂P.prod dt₁) =
      ∫ x, hGrid N R.L x * f (nodeAt N x) ∂spreadRect 1 := by
  have hi := hA.mul_bdd (c := C)
    (hf.comp (measurable_snd.prodMk hU)).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb _)
  have hj := hh.mul_bdd (c := C)
    (hf.comp (nodeAt_meas N)).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb _)
  simp only [Function.comp_apply] at hi hj
  rw [integral_prod_symm _ hi, integral_prod _ hj]
  apply integral_congr_ae
  filter_upwards [hrow,ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) 1) measurableSet_Ioc]
    with t ht hT
  have h := ht (fun y a => a * f (t,y))
  simp only [← mul_assoc, R.A0_cancel (Ioc_subset_Icc_self hT)] at h
  exact h.trans (cells_test R.L hN f t).symm

theorem exact_cellwise_test (hN : 0 < N) (hrow : R.Rows P N U A)
    (hU : Measurable U) (hA : Integrable A (P.prod dt₁))
    (hh : Integrable (hGrid N R.L) (spreadRect 1))
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) (hc : Cellwise N f) :
    (∫ w, A w * f (w.2,U w) ∂P.prod dt₁) =
      ∫ x, hGrid N R.L x * f x ∂spreadRect 1 := by
  rw [exact_node_test hN hrow hU hA hh hf hb]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  rcases x with ⟨t,y⟩
  change hGrid N R.L (t,y) * f (nodeAt N (t,y)) = hGrid N R.L (t,y) * f (t,y)
  by_cases h : ∃ k ≤ N, y ∈ cell N k
  · obtain ⟨k,hk,hy⟩ := h
    rw [nodeAt_cell hk hy,hc t k hk y hy]
  · push Not at h
    simp only [hGrid,steps_zero _ h,zero_mul]

end LSV.RigidityGrid
