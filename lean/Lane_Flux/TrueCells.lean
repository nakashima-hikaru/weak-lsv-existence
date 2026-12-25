module

public import Lane_Flux.CellCoefficients

@[expose] public section

/-!
# §5. From the flux identities to the actual H_h, F_h and Q_h

All cell equalities follow from the a.e.-time moment identities. In
particular it is only the *lower* bound by the absolutely continuous
part of q that is needed for Q_h.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace LSV.BernsteinGrid

lemma steps_le {N : ℕ} {v w : ℕ → ℝ} (h : ∀ k ≤ N, v k ≤ w k) (x : ℝ) :
    steps N v x ≤ steps N w x := by
  by_cases hx : ∃ k ≤ N, x ∈ cell N k
  · obtain ⟨k,hk,hx⟩ := hx
    rw [steps_eq _ hk hx,steps_eq _ hk hx]
    exact h k hk
  · push Not at hx
    rw [steps_zero _ hx,steps_zero _ hx]

lemma steps_congr {N : ℕ} {v w : ℕ → ℝ} (h : ∀ k ≤ N, v k = w k) (x : ℝ) :
    steps N v x = steps N w x :=
  le_antisymm (steps_le (fun k hk ↦ (h k hk).le) x)
    (steps_le (fun k hk ↦ (h k hk).ge) x)

lemma hGrid_cells {N : ℕ} (hN : 0 < N) (L : ℝ → Measure ℝ) :
    hGrid N L = cellGrid N L hCoeff := by
  funext z
  apply steps_congr
  intro k hk
  change (k:ℝ) * mass (L z.1) N k = N * (hCoeff (site N k) * mass (L z.1) N k)
  rw [hCoeff_unit (site_mem hN hk),site]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

lemma fGrid_cells {N : ℕ} (hN : 0 < N) (L : ℝ → Measure ℝ) :
    fGrid N L = cellGrid N L fCoeff := by
  funext z
  apply steps_congr
  intro k hk
  rw [F,H,fCoeff_unit (site_mem hN hk),site]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

lemma density_self_extend {π : Measure ST} [IsFiniteMeasure π] {T : ℝ}
    (hs : ∀ᵐ z ∂π, z.2 ∈ Icc (0:ℝ) 1) :
    ∀ᵐ z ∂spreadRect T, rootDensity π (spreadRect T) z ≠ 0 → z.2 ∈ Icc (0:ℝ) 1 :=
  (density_support _ hs).mono fun _ h hn ↦ h (lt_of_le_of_ne (density_nonneg _ _ _) (Ne.symm hn))

lemma timeProject_nn {g : ST → ℝ} (hg : ∀ z, 0 ≤ g z) (N : ℕ) (z : ST) :
    0 ≤ timeProject N g z := by
  unfold timeProject project steps
  apply Finset.sum_nonneg
  intro k _
  apply indicator_nonneg
  intro _ _
  exact mul_nonneg (Nat.cast_nonneg _) (integral_nonneg_of_ae
    (unitVol_support.mono fun u hu ↦ mul_nonneg (hg (z.1,u)) (bin_nonneg hu.1 hu.2 N k)))

variable {T : ℝ} {q : ℝ → ProbabilityMeasure ℝ} {w : ST → ℝ} {K : ℝ}

theorem qGrid_dominates (hq : Measurable q)
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1) (N : ℕ) :
    timeProject N (rootDensity (occ T q hq) (spreadRect T)) ≤ᵐ[spreadRect T] qGrid N q := by
  have hle := density_le (occ T q hq) (spreadRect T)
  have he := weighted_unit (T := T) (g := rootDensity (occ T q hq) (spreadRect T))
    (ae_mono hle ((occ_support hq hs).mono fun _ h ↦ Ioo_subset_Icc_self h))
  have h := monoMoment_le_of_measure hs (rootDensity_meas _ _) (density_nonneg _ _)
    ((density_integrable _ _).mono_measure (rectVol_le_spread T)) (he.le.trans hle) N
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with z hz
  exact steps_le (fun k _ ↦ mul_le_mul_of_nonneg_left (hz k) (Nat.cast_nonneg _)) z.2

lemma cellGrid_identify {hq : Measurable q}
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w (occ T q hq))
    (hd : FluxDensities (occ T q hq) (spreadRect T) w K)
    (N : ℕ) (v : ℝ → ℝ) :
    cellGrid N (spatialL q w) v =ᵐ[spreadRect T] (fun z ↦
      timeProject N (fun x ↦ w x * rootDensity (occ T q hq) (spreadRect T) x) z *
      cellCoeff N v z) := by
  let π := occ T q hq
  let μ := spreadRect T
  let g (x : ST) := w x * rootDensity π μ x
  have hg : Measurable g := hm.mul (rootDensity_meas π μ)
  have hgn (x : ST) : 0 ≤ g x := mul_nonneg (hw x) (density_nonneg _ _ _)
  have hgi : Integrable g μ :=
    density_weighted_int hm (ae_of_all _ hw) (weighted_finite hi hw)
  have hs' : ∀ᵐ z ∂weighted μ g, z.2 ∈ Icc (0:ℝ) 1 := by
    rw [show weighted μ g = weighted π w from hd.law]
    exact weighted_support hm ((occ_support hq hs).mono fun _ h ↦ Ioo_subset_Icc_self h)
  have h := monoMoment_eq_of_measure hs hm hw hi hg hgn
    (hgi.mono_measure (rectVol_le_spread T)) ((weighted_unit hs').trans hd.law) N
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with z hz
  simp only [cellGrid,weightedCells,timeProject,project,cellCoeff,steps_mul]
  apply steps_congr
  intro k _
  change (N:ℝ) * (v (site N k) * mass (spatialL q w z.1) N k) =
    N * monoMoment g N k z.1 * v (site N k)
  rw [hz k]
  ring

theorem gridRate_convergence {hq : Measurable q}
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w (occ T q hq))
    (hd : FluxDensities (occ T q hq) (spreadRect T) w K) (v : ℝ →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ z, |cellGrid N (spatialL q w) v z -
      gridDensity (occ T q hq) (spreadRect T) w v z| ∂spreadRect T) atTop (𝓝 0) := by
  let π := occ T q hq
  let μ := spreadRect T
  let g (x : ST) := w x * rootDensity π μ x
  have hg : Measurable g := hm.mul (rootDensity_meas π μ)
  have hgi : Integrable g μ :=
    density_weighted_int hm (ae_of_all _ hw) (weighted_finite hi hw)
  have hs' : ∀ᵐ z ∂μ, g z ≠ 0 → z.2 ∈ Icc (0:ℝ) 1 := by
    filter_upwards [density_self_extend (T := T)
      ((occ_support hq hs).mono fun _ h ↦ Ioo_subset_Icc_self h)] with z hz
    exact fun h ↦ hz (right_ne_zero_of_mul h)
  refine (bernsteinL1_weighted hg hgi hs' v).congr fun N ↦ integral_congr_ae ?_
  filter_upwards [cellGrid_identify hs hm hw hi hd N v] with z hz
  rw [hz,gridDensity]
  exact congrArg (fun a ↦ |timeProject N g z * cellCoeff N v z - a|) (mul_comm _ _)

lemma SliceFamily.fGrid_nn {L : ℝ → Measure ℝ} (h : SliceFamily T L)
    {N : ℕ} (hN : 0 < N) :
    ∀ᵐ z ∂spreadRect T, 0 ≤ fGrid N L z := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.support] with z hz
  let _ := hz.1
  unfold fGrid steps
  apply Finset.sum_nonneg
  intro k hk
  apply indicator_nonneg
  intro _ _
  exact mul_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (site_mem hN (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).2))
    (H_nonneg hz.2 N k)

end LSV.BernsteinGrid
