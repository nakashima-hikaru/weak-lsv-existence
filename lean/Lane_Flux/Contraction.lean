module

public import Lane_Flux.Cells

@[expose] public section

/-!
# §5, bernsteinL1. Contraction of the cell projection

The input may be a signed density. We integrate the distance on [-1,2]
after extending the target by zero outside the unit interval.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace LSV.BernsteinGrid

def binMoment (N k : ℕ) (g : ℝ → ℝ) : ℝ := ∫ u, g u * bin N u k ∂unitVol

def project (N : ℕ) (g : ℝ → ℝ) :=
  steps N (fun k ↦ (N:ℝ)*binMoment N k g)

def extendUnit (g : ℝ → ℝ) := (Icc (0:ℝ) 1).indicator g

lemma restrict_spread_unit : spreadVol.restrict (Icc 0 1) = unitVol := by
  unfold spreadVol unitVol timeVol
  rw [Measure.restrict_restrict measurableSet_Icc, restrict_Ioc_eq_restrict_Icc,
     inter_eq_self_of_subset_left (Icc_subset_Icc (by norm_num) (by norm_num))]

lemma extendUnit_int {g : ℝ → ℝ} (hg : Integrable g unitVol) :
    Integrable (extendUnit g) spreadVol := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Icc
  rwa [IntegrableOn,restrict_spread_unit]

lemma extendUnit_integral (g : ℝ → ℝ) :
    ∫ y, extendUnit g y ∂spreadVol = ∫ u, g u ∂unitVol := by
  rw [extendUnit,integral_indicator measurableSet_Icc,restrict_spread_unit]

lemma extendUnit_dist (f g : ℝ → ℝ) :
    (∫ y, |extendUnit f y - extendUnit g y| ∂spreadVol) =
        ∫ u, |f u-g u| ∂unitVol := by
  rw [← extendUnit_integral]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : y ∈ Icc (0:ℝ) 1 <;> simp [extendUnit,h]

lemma binMoment_int {g : ℝ → ℝ} (hg : Integrable g unitVol) (N k : ℕ) :
    Integrable (fun u ↦ g u * bin N u k) unitVol := by
  apply hg.mul_bdd (c := (1:ℝ)) (bin_continuous N k).aestronglyMeasurable
  filter_upwards [unitVol_support] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (bin_nonneg hu.1 hu.2 N k)]
  exact bin_le_one hu.1 hu.2 N k

lemma binMoment_sum {g : ℝ → ℝ} (hg : Integrable g unitVol) (N : ℕ) :
    ∑ k ∈ Finset.range (N+1), binMoment N k g = ∫ u, g u ∂unitVol := by
  unfold binMoment
  rw [← integral_finsetSum _ (fun k _ ↦ binMoment_int hg N k)]
  apply integral_congr_ae
  filter_upwards [unitVol_support] with u hu
  rw [← Finset.mul_sum,bin_mass hu.1 hu.2, mul_one]

lemma binMoment_abs {g : ℝ → ℝ} (N k : ℕ) :
    |binMoment N k g| ≤ binMoment N k (fun u ↦ |g u|) := by
  unfold binMoment
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [unitVol_support] with u hu
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (bin_nonneg hu.1 hu.2 N k)]

lemma project_int (N : ℕ) (g : ℝ → ℝ) : Integrable (project N g) spreadVol :=
  steps_int _ _

lemma project_mass {N : ℕ} (hN : 0 < N) {g : ℝ → ℝ} (hg : Integrable g unitVol) :
    (∫ y, project N g y ∂spreadVol) = ∫ u, g u ∂unitVol := by
  rw [project,steps_integral hN,← binMoment_sum hg N]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hN.ne'), one_mul]

lemma project_dist_eq {N : ℕ} (hN : 0 < N) (f g : ℝ → ℝ) :
    (∫ y, |project N f y - project N g y| ∂spreadVol) =
      ∑ k ∈ Finset.range (N+1), |binMoment N k f - binMoment N k g| := by
  simp_rw [project,steps_dist]
  rw [steps_integral hN]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_sub,abs_mul, abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N),
    ← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hN.ne'),one_mul]

theorem project_contraction {N : ℕ} (hN : 0 < N) {f g : ℝ → ℝ}
    (hf : Integrable f unitVol) (hg : Integrable g unitVol) :
    (∫ y, |project N f y - project N g y| ∂spreadVol) ≤ ∫ u, |f u - g u| ∂unitVol := by
  have hd : Integrable (fun u ↦ |f u - g u|) unitVol := (hf.sub hg).abs
  rw [project_dist_eq hN,← binMoment_sum hd N]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have he : binMoment N k f - binMoment N k g = binMoment N k (fun u ↦ f u-g u) := by
    unfold binMoment
    simp_rw [sub_mul]
    rw [integral_sub (binMoment_int hf _ _) (binMoment_int hg _ _)]
  rw [he]
  exact binMoment_abs N k

lemma project_abs_bound {N : ℕ} (hN : 0 < N) {f : ℝ → ℝ}
    (hf : Integrable f unitVol) :
    (∫ y, |project N f y| ∂spreadVol) ≤ ∫ u, |f u| ∂unitVol := by
  simpa [project,steps,binMoment] using project_contraction hN hf (integrable_const (0:ℝ))

end LSV.BernsteinGrid
