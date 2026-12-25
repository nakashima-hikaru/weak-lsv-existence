module

public import LSV.BernsteinStencil
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

/-!
# §5. The exact Bernstein reference masses and the weak rate identity

Measures here are q_t and L_t on the real line, carried by the open
interval. Functions outside [0,1] never contribute to the integrals.
-/

noncomputable section
open MeasureTheory Set
namespace LSV.BernsteinGrid

def site (N k : ℕ) := (k:ℝ) / (N:ℝ)
def mass (ν : Measure ℝ) (N k : ℕ) := ∫ u, bin N u k ∂ν
def H (L : Measure ℝ) (N k : ℕ) := (k:ℝ) * mass L N k
def F (L : Measure ℝ) (N k : ℕ) := (1/2:ℝ) * (1 - site N k) * H L N k

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

lemma bin_integrable (hν : ∀ᵐ u ∂ν, u ∈ Icc (0:ℝ) 1) (N k : ℕ) :
    Integrable (fun u ↦ bin N u k) ν := by
  apply (integrable_const (1:ℝ)).mono' (bin_continuous N k).aestronglyMeasurable
  filter_upwards [hν] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (bin_nonneg hu.1 hu.2 N k)]
  exact bin_le_one hu.1 hu.2 N k

omit [IsFiniteMeasure ν] in
lemma mass_nonneg (hν : ∀ᵐ u ∂ν, u ∈ Icc (0:ℝ) 1) (N k : ℕ) :
    0 ≤ mass ν N k := by
  apply integral_nonneg_of_ae
  filter_upwards [hν] with u hu
  exact bin_nonneg hu.1 hu.2 N k

theorem integrated_basis (hν : ∀ᵐ u ∂ν, u ∈ Icc (0:ℝ) 1) (N : ℕ) (f : ℕ → ℝ) :
    (∫ u, bern N u f ∂ν) = ∑ k ∈ Finset.range (N+1), f k * mass ν N k := by
  calc
    _ = ∫ u, ∑ k ∈ Finset.range (N+1), f k * bin N u k ∂ν := by
      apply integral_congr_ae
      filter_upwards [hν] with u hu
      exact bern_expand hu.1 hu.2 N f
    _ = _ := by
      rw [integral_finsetSum _ (fun k _ ↦ (bin_integrable hν N k).const_mul (f k))]
      simp only [integral_const_mul, mass]

theorem mass_pos [IsProbabilityMeasure ν] (hν : ∀ᵐ u ∂ν, u ∈ Ioo (0:ℝ) 1)
    {N k : ℕ} (hk : k ≤ N) : 0 < mass ν N k := by
  have hν' : ∀ᵐ u ∂ν, u ∈ Icc (0:ℝ) 1 := hν.mono (fun _ hu ↦ Ioo_subset_Icc_self hu)
  have h0 : 0 ≤ᵐ[ν] (fun u ↦ bin N u k) :=
    hν'.mono (fun _ hu ↦ bin_nonneg hu.1 hu.2 N k)
  refine lt_of_le_of_ne (mass_nonneg hν' N k) ?_
  intro he
  have h := (integral_eq_zero_iff_of_nonneg_ae h0 (bin_integrable hν' N k)).1 he.symm
  obtain ⟨u,hu,hu'⟩ := (hν.and h).exists
  exact (bin_pos hu.1 hu.2 hk).ne' hu'

theorem mass_sum (hν : ∀ᵐ u ∂ν, u ∈ Icc (0:ℝ) 1) (N : ℕ) :
    ∑ k ∈ Finset.range (N+1), mass ν N k = ν.real univ := by
  simpa [bern_const] using (integrated_basis hν N (fun _ ↦ 1)).symm

lemma site_eq (N k : ℕ) : site N k = (N:ℝ)⁻¹ * k := by
  simp [site, div_eq_mul_inv, mul_comm]

lemma mean_site {N : ℕ} (hN : 0 < N) (u : ℝ) :
    bern N u (site N) = u := by
  rw [show site N = fun k : ℕ ↦ (N:ℝ)⁻¹ * k from funext (site_eq N),
      bern_mul, bern_linear]
  field_simp

theorem H_sum (hν : ∀ᵐ u ∂ν, u ∈ Icc (0:ℝ) 1) {N : ℕ} (hN : 0 < N) :
    ∑ k ∈ Finset.range (N+1), (N:ℝ)⁻¹ * H ν N k = ∫ u, u ∂ν := by
  simpa only [mean_site hN, site_eq, H, mul_assoc] using
    (integrated_basis hν N (site N)).symm

def gen (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  1/2 * u * (1-u) * deriv (deriv f) u - u * deriv f u

theorem reference_weak (hν : ∀ᵐ u ∂ν, u ∈ Icc (0:ℝ) 1) {N : ℕ} (hN : 2 ≤ N)
    (f : ℕ → ℝ) :
    (∫ u, gen (fun x ↦ bern N x f) u ∂ν) =
      ∑ k ∈ Finset.range (N+1), (N * F ν N k * lap f k - H ν N k * back f k) := by
  let g : ℕ → ℝ := fun k ↦ 1/2 * k * ((N:ℝ)-k) * lap f k - k * back f k
  have he : (fun u ↦ gen (fun x ↦ bern N x f) u) =ᵐ[ν] fun u ↦ bern N u g := by
    filter_upwards [hν] with u hu
    exact (weak_generator hN hu.1 hu.2 f).trans (bern_expand hu.1 hu.2 N g).symm
  rw [integral_congr_ae he, integrated_basis hν]
  apply Finset.sum_congr rfl
  intro k hk
  unfold g F H site
  have hnn : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  field_simp

end LSV.BernsteinGrid
