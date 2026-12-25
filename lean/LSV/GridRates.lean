module

public import LSV.GridBlock

@[expose] public section

/-!
# §5. Genuine everywhere nonnegative Borel versions of the rates

The setting in `Input` only requires a.e. measurability in time.
Zero continuation and a choice of representatives do not change
any cell integrals. All identities hold together outside one null
set, uniformly over the finite state space.
-/
noncomputable section
open MeasureTheory Filter Set
namespace LSV.BernsteinGrid.Block
open Split
variable {ι : Type*} [Fintype ι] {N : ℕ} (B : Block ι N)

def speed (k : Node N) (i : ι) : ℝ → ℝ :=
  (Icc B.s B.b).indicator (fun t ↦ if k = 0 then 0 else
    max ((B.raw_int k i).aestronglyMeasurable.mk (fun t ↦ B.raw t k i) t) 0)

lemma speed_meas (k : Node N) (i : ι) : Measurable (B.speed k i) := by
  apply Measurable.indicator _ measurableSet_Icc
  by_cases h : k = 0
  · simp only [ite_eq_left h]
    exact measurable_const
  · simp only [ite_eq_right h]
    exact (B.raw_int k i).aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const

lemma speed_nonneg (k : Node N) (i : ι) (t : ℝ) : 0 ≤ B.speed k i t := by
  unfold speed
  rw [indicator_apply]
  split_ifs <;> first | exact le_rfl | exact le_max_right _ _

lemma speed_zero (i : ι) (t : ℝ) : B.speed 0 i t = 0 := by simp [speed]

theorem simultaneous :
    ∀ᵐ t ∂volume.restrict (Icc B.s B.b), ∀ k i, B.speed k i t = B.raw t k i := by
  simp only [ae_all_iff]
  intro k i
  filter_upwards [(B.raw_int k i).aestronglyMeasurable.ae_eq_mk,
    ae_restrict_mem measurableSet_Icc, B.raw_nonneg] with t he ht hn
  by_cases h : k = 0
  · rw [h,B.speed_zero,B.raw_zero]; rfl
  · rw [speed,indicator_of_mem ht,ite_eq_right h,← he,max_eq_left (hn k i)]

lemma speed_int (k : Node N) (i : ι) : Integrable (B.speed k i) := by
  have hi : IntegrableOn (B.speed k i) (Icc B.s B.b) :=
    (B.raw_int k i).congr (B.simultaneous.mono fun t ht ↦ (ht k i).symm)
  simpa [speed,Set.indicator_indicator] using hi.integrable_indicator measurableSet_Icc

def plus (k : Node N) (i : ι) (t : ℝ) := up (site N k) (N:ℝ)⁻¹ (B.speed k i t)
def minus (k : Node N) (i : ι) (t : ℝ) := down (site N k) (N:ℝ)⁻¹ (B.speed k i t)
def quad (k : Node N) (i : ι) (t : ℝ) := bracket (site N k) (N:ℝ)⁻¹ (B.speed k i t)

lemma plus_meas (k : Node N) (i : ι) : Measurable (B.plus k i) :=
  (measurable_const.mul (B.speed_meas k i)).div_const _

lemma minus_meas (k : Node N) (i : ι) : Measurable (B.minus k i) :=
  (measurable_const.mul (B.speed_meas k i)).div_const _

lemma plus_int (k : Node N) (i : ι) : Integrable (B.plus k i) :=
  ((B.speed_int k i).const_mul _).div_const _

lemma minus_int (k : Node N) (i : ι) : Integrable (B.minus k i) :=
  ((B.speed_int k i).const_mul _).div_const _

lemma plus_nonneg (k : Node N) (i : ι) (t : ℝ) : 0 ≤ B.plus k i t :=
  (jump_pos (B.site_mem k).2 B.mesh.1 (B.speed_nonneg k i t)).1

lemma minus_nonneg (k : Node N) (i : ι) (t : ℝ) : 0 ≤ B.minus k i t :=
  (jump_pos (B.site_mem k).2 B.mesh.1 (B.speed_nonneg k i t)).2

lemma outward_zero (i : ι) (t : ℝ) :
    B.minus 0 i t = 0 ∧ B.plus (Fin.last N) i t = 0 := by
  simp [minus,plus,Split.up,Split.down,speed_zero,site,B.degree.ne']

theorem characteristics (k : Node N) (i : ι) (t : ℝ) :
    (N:ℝ)⁻¹ * (B.plus k i t - B.minus k i t) = -B.speed k i t ∧
    ((N:ℝ)⁻¹)^2 * (B.plus k i t + B.minus k i t) = B.quad k i t ∧
    B.quad k i t ∈ Icc (0:ℝ) (2 * B.speed k i t) :=
  ⟨jump_drift _ _ B.mesh.1, jump_bracket _ _ B.mesh.1,
    bracket_range (B.site_mem k) (Ioc_subset_Icc_self B.mesh) (B.speed_nonneg k i t)⟩

def intensity (t : ℝ) := ∑ k, ∑ i, (B.plus k i t + B.minus k i t)

lemma intensity_meas : Measurable B.intensity := by
  exact Finset.measurable_fun_sum _ fun k _ ↦ Finset.measurable_fun_sum _ fun i _ ↦
    (B.plus_meas k i).add (B.minus_meas k i)

lemma intensity_integrable : Integrable B.intensity :=
  integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun i _ ↦
    (B.plus_int k i).add (B.minus_int k i)

lemma dominates (k : Node N) (i : ι) (t : ℝ) :
    B.plus k i t + B.minus k i t ≤ B.intensity t := by
  have hn (l : Node N) (j : ι) := add_nonneg (B.plus_nonneg l j t) (B.minus_nonneg l j t)
  exact (Finset.single_le_sum (fun j _ ↦ hn k j) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (fun l _ ↦ Finset.sum_nonneg fun j _ ↦ hn l j) (Finset.mem_univ k))

theorem projection_ae :
    ∀ᵐ t ∂volume.restrict (Icc B.s B.b), ∀ k,
      ∑ i, B.n t k i * B.speed k i t = (N:ℝ)⁻¹ * H (B.L t) N k := by
  filter_upwards [B.simultaneous,ae_restrict_mem measurableSet_Icc] with t he ht
  intro k
  simp_rw [he,B.projection ht]

end LSV.BernsteinGrid.Block
