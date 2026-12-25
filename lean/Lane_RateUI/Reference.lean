module

public import Lane_RateUI.Rate
public import Lane_Flux.Reference
public import LSV.GridRates

@[expose] public section

/-! §7 (gridmass) and (refUI) from the node probabilities defined using Bernstein polynomials.
Only the prescribed measure and its integrable Borel weight enter the bound. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.BernsteinGrid

structure Reference where
  q : ℝ → ProbabilityMeasure ℝ
  w : ST → ℝ
  hq : Measurable q
  support : ∀ t ∈ Icc (0:ℝ) 1, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1
  meas : Measurable w
  nn : ∀ x, 0 ≤ w x
  int : Integrable w (occ 1 q hq)

namespace Reference

variable (R : Reference)

abbrev law : Measure ST := occ 1 R.q R.hq
abbrev L (t : ℝ) := spatialL R.q R.w t
abbrev A0 (N : ℕ) (t : ℝ) (k : Node N) : ℝ :=
  Split.refSpeed (N:ℝ)⁻¹ (H (R.L t) N k) (Q R.q N t k)

/-- Equality of the time slices against arbitrary functions of the node and
its reference rate; the right side is a finite sum. -/
def Rows {E : Type*} [MeasurableSpace E] (μ : Measure E) (N : ℕ)
    (U A : E × ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂dt₁, ∀ f : ℝ → ℝ → ℝ, (∫ ω, f (U (ω,t)) (A (ω,t)) ∂μ) =
    ∑ k : Node N, Q R.q N t k * f (site N k) (R.A0 N t k)

lemma Q_pos {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {N : ℕ} (k : Node N) :
    0 < Q R.q N t k := mass_pos (R.support t ht) (Nat.le_of_lt_succ k.isLt)

lemma Q_meas {N : ℕ} (k : Node N) : Measurable (fun t => Q R.q N t k) :=
  (((bin_continuous N k).measurable.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
    (κ:=refKernel R.q R.hq)).measurable

lemma A0_meas {N : ℕ} (k : Node N) : Measurable (fun t => R.A0 N t k) :=
  (measurable_const.mul (H_meas R.hq R.meas R.nn _ _)).div (R.Q_meas k)

lemma A0_cancel {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {N : ℕ} (k : Node N) :
    Q R.q N t k * R.A0 N t k = (N:ℝ)⁻¹ * H (R.L t) N k :=
  Split.ref_cancel (R.Q_pos ht k) _ _

lemma basis_identity {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hi : Integrable (fun u => R.w (t,u)) (R.q t : Measure ℝ))
    {N : ℕ} (k : Node N) (c : ℝ) :
    Q R.q N t k * (R.A0 N t k - c) =
      ∫ u, (site N k * R.w (t,u) - c) * bin N u k ∂(R.q t : Measure ℝ) := by
  have hs := R.support t ht
  have h1 := bin_weight_integrable hs hi N k
  have h2 := bin_integrable (hs.mono (fun _ h => Ioo_subset_Icc_self h)) N k
  have he : mass (R.L t) N k = ∫ u, R.w (t,u) * bin N u k ∂(R.q t : Measure ℝ) :=
    weighted_integral (slice_meas R.meas t) (fun u => R.nn (t,u)) _
  rw [mul_sub, R.A0_cancel ht]
  simp only [sub_mul, mul_assoc]
  rw [integral_sub (h1.const_mul _) (h2.const_mul _),integral_const_mul,integral_const_mul,
    site_eq,H,he]
  unfold Q mass
  ring

lemma tail_basis {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hi : Integrable (fun u => R.w (t,u)) (R.q t : Measure ℝ))
    {N : ℕ} (hN : 0 < N) (k : Node N) {c : ℝ} (_hc : 0 ≤ c) :
    Q R.q N t k * (if 2*c < R.A0 N t k then R.A0 N t k else 0) ≤
      2 * ∫ u, max (R.w (t,u)-c) 0 * bin N u k ∂(R.q t : Measure ℝ) := by
  have hs := R.support t ht
  split
  · next h =>
    calc
      _ ≤ 2 * (Q R.q N t k * (R.A0 N t k - c)) := by
        nlinarith [mul_nonneg (R.Q_pos ht k).le (sub_nonneg.mpr h.le)]
      _ ≤ _ := by
        rw [R.basis_identity ht hi k c]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply integral_mono_ae
          (bin_weight_integrable hs ((hi.const_mul (site N k)).sub (integrable_const c)) N k)
          (bin_weight_integrable hs (hi.sub (integrable_const c)).pos_part N k)
        filter_upwards [hs] with u hu
        apply mul_le_mul_of_nonneg_right _ (bin_nonneg hu.1.le hu.2.le N k)
        exact (sub_le_sub_right (mul_le_of_le_one_left (R.nn (t,u))
          (site_bound hN k).2) c).trans (le_max_left _ _)
  · rw [mul_zero]
    apply mul_nonneg (by norm_num)
    apply integral_nonneg_of_ae
    filter_upwards [hs] with u hu
    exact mul_nonneg (le_max_right _ _) (bin_nonneg hu.1.le hu.2.le N k)

lemma tail_sum {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hi : Integrable (fun u => R.w (t,u)) (R.q t : Measure ℝ))
    {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 ≤ c) :
    (∑ k : Node N, Q R.q N t k * (if 2*c < R.A0 N t k then R.A0 N t k else 0)) ≤
      2 * ∫ u, max (R.w (t,u)-c) 0 ∂(R.q t : Measure ℝ) := by
  have hs := R.support t ht
  refine (Finset.sum_le_sum (s:=Finset.univ) fun k _ => R.tail_basis ht hi hN k hc).trans ?_
  erw [← Finset.mul_sum, ← integral_finsetSum Finset.univ (fun (k : Node N) _ =>
    bin_weight_integrable hs (hi.sub (integrable_const c)).pos_part N k)]
  apply le_of_eq
  congr 1
  apply integral_congr_ae
  filter_upwards [hs] with u hu
  have hh : (∑ k : Node N, bin N u k) = 1 :=
    (Fin.sum_univ_eq_sum_range (bin N u) _).trans (bin_mass hu.1.le hu.2.le _)
  rw [← Finset.mul_sum,hh,mul_one]
  rfl

section One
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {N : ℕ} {U A : E × ℝ → ℝ}

theorem mean (hN : 0 < N) (h : R.Rows μ N U A) (hi : Integrable A (μ.prod dt₁)) :
    (∫ x, A x ∂μ.prod dt₁) = ∫ t, totalRate R.L t ∂dt₁ := by
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [h, spatialL_good R.support R.meas R.nn R.int,
    ae_restrict_mem (μ:=volume) (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with t ht hL hT
  have := hL.1
  have he := ht (fun _ a => a)
  simp only [R.A0_cancel (Ioc_subset_Icc_self hT)] at he
  rw [he]
  exact (Fin.sum_univ_eq_sum_range (fun k => (N:ℝ)⁻¹ * H (R.L t) N k) (N+1)).trans
    (H_sum hL.2 hN)

theorem tail_bound (hN : 0 < N) (h : R.Rows μ N U A) (hm : Measurable A)
    (hi : Integrable A (μ.prod dt₁)) {c : ℝ} (hc : 0 ≤ c) :
    (∫ x, tail A (2*c) x ∂μ.prod dt₁) ≤
      2 * ∫ z, max (R.w z - c) 0 ∂R.law := by
  have h1 := tail_int hi hm (2*c)
  have h2 : Integrable (fun z => max (R.w z - c) 0) R.law :=
    (R.int.sub (integrable_const c)).pos_part
  have h3 := occ_aggregate ((R.meas.sub measurable_const).max measurable_const) h2
  rw [integral_prod_symm _ h1,Measure.integral_compProd h2, ← integral_const_mul]
  apply integral_mono_ae h1.integral_prod_right (h3.const_mul _)
  filter_upwards [h,occ_slice R.int,ae_restrict_mem (μ:=volume)
    (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with t ht hs hT
  exact (ht (fun _ a => if 2*c < a then a else 0)).le.trans
    (R.tail_sum (Ioc_subset_Icc_self hT) hs hN hc)

end One

theorem refUI {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    {P : (j : ℕ) → Measure (Ω j)} [∀ j, IsProbabilityMeasure (P j)]
    {N : ℕ → ℕ} {U A : (j : ℕ) → Ω j × ℝ → ℝ} (hN : ∀ j, 0 < N j)
    (h : ∀ j, R.Rows (P j) (N j) (U j) (A j))
    (hm : ∀ j, Measurable (A j)) (hi : ∀ j, Integrable (A j) ((P j).prod dt₁)) :
    RefUI P A := by
  intro e he
  obtain ⟨n,hn,h1⟩ := (((upper_lim R.int).eventually_le_const
    (half_pos he)).and (eventually_ge_atTop 1)).exists
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from h1)
  refine ⟨2*(n:ℝ),by positivity,fun j =>
    (R.tail_bound (hN j) (h j) (hm j) (hi j) hn'.le).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2)).trans (by linarith)

end Reference
end LSV.RateControl
