module

public import Lane_RateUI.Reference
public import LSV.BernsteinLimit

@[expose] public section

/-! §7 (transfer) for every continuous test on the compact square. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.BernsteinGrid

abbrev Test := C(I × I, ℝ)

/-- Outside the square any extension would give the same tested laws. -/
def testValue (g : Test) (t u : ℝ) : ℝ :=
  g (Set.projIcc 0 1 zero_le_one t, Set.projIcc 0 1 zero_le_one u)

lemma test_bound (g : Test) (t u : ℝ) : |testValue g t u| ≤ ‖g‖ := by
  rw [← Real.norm_eq_abs]
  exact g.norm_coe_le_norm _

lemma test_cont (g : Test) : Continuous (Function.uncurry (testValue g)) :=
  g.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
    (continuous_projIcc.comp continuous_snd))

namespace Reference

variable (R : Reference)

def loss (g : Test) (N : ℕ) (z : ST) : ℝ :=
  ∑ k : Node N, |site N k * R.w z - testValue g z.1 (site N k)| * bin N z.2 k

lemma loss_meas (g : Test) (N : ℕ) : Measurable (R.loss g N) := by
  refine Finset.measurable_sum _
    (f:=fun (k : Node N) (z : ST) =>
      |site N k * R.w z - testValue g z.1 (site N k)| * bin N z.2 k) ?_
  intro k _
  have ht : Measurable (fun z : ST => site N k * R.w z - testValue g z.1 (site N k)) :=
    ((measurable_const (a:=site N k)).mul R.meas).sub ((test_cont g).measurable.comp
      (measurable_fst.prodMk (measurable_const (a:=site N k))))
  exact (continuous_abs.measurable.comp ht).mul
    ((bin_continuous N k).measurable.comp measurable_snd)

lemma loss_bound (g : Test) {N : ℕ} (hN : 0 < N) :
    ∀ᵐ z ∂R.law, ‖R.loss g N z‖ ≤ R.w z + ‖g‖ := by
  filter_upwards [occ_support R.hq R.support] with z hz
  have hb (k : Node N) := bin_nonneg hz.1.le hz.2.le N k
  have hh : (∑ k : Node N, bin N z.2 k) = 1 :=
    (Fin.sum_univ_eq_sum_range (bin N z.2) _).trans (bin_mass hz.1.le hz.2.le _)
  have hn : 0 ≤ R.loss g N z := Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hb k)
  rw [Real.norm_of_nonneg hn]
  calc
    _ ≤ ∑ k : Node N, (R.w z + ‖g‖) * bin N z.2 k := by
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_right _ (hb k)
      refine (abs_sub _ _).trans (add_le_add ?_ (test_bound _ _ _))
      rw [abs_of_nonneg (mul_nonneg (site_bound hN k).1 (R.nn z))]
      exact mul_le_of_le_one_left (R.nn z) (site_bound hN k).2
    _ = _ := by rw [← Finset.mul_sum,hh,mul_one]

lemma loss_int (g : Test) {N : ℕ} (hN : 0 < N) :
    Integrable (R.loss g N) R.law :=
  (R.int.add (integrable_const ‖g‖)).mono' (R.loss_meas g N).aestronglyMeasurable
    (R.loss_bound g hN)

lemma loss_point (g : Test) {z : ST} (hz : z.2 ∈ Icc (0:ℝ) 1) :
    Tendsto (fun N => R.loss g N z) atTop
      (𝓝 |z.2 * R.w z - testValue g z.1 z.2|) := by
  let f : C(I,ℝ) := ⟨fun u => |(u:ℝ)*R.w z - testValue g z.1 u|,
    (continuous_subtype_val.mul continuous_const |>.sub
      ((test_cont g).comp (continuous_const.prodMk continuous_subtype_val))).abs⟩
  let u : I := ⟨z.2,hz⟩
  have hf := (ContinuousMap.tendsto_iff_tendstoUniformly.mp
    (bernsteinApproximation_uniform f)).tendsto_at u
  apply hf.congr
  intro N
  rw [bernsteinApproximation.apply]
  unfold loss
  apply Finset.sum_congr rfl
  intro k _
  rw [bernstein_apply,bin_formula,smul_eq_mul,mul_comm]
  rfl

theorem loss_limit (g : Test) {N : ℕ → ℕ} (hN : ∀ j, 0 < N j)
    (hn : Tendsto N atTop atTop) :
    Tendsto (fun j => ∫ z, R.loss g (N j) z ∂R.law) atTop
      (𝓝 (∫ z, |z.2 * R.w z - testValue g z.1 z.2| ∂R.law)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => R.w z + ‖g‖)
    (fun j => (R.loss_meas g _).aestronglyMeasurable) (R.int.add (integrable_const _))
    (fun j => R.loss_bound g (hN j)) ?_
  filter_upwards [occ_support R.hq R.support] with z hz
  exact (R.loss_point g (Ioo_subset_Icc_self hz)).comp hn

lemma transfer_basis {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hi : Integrable (fun u => R.w (t,u)) (R.q t : Measure ℝ))
    {N : ℕ} (k : Node N) (c : ℝ) :
    Q R.q N t k * |R.A0 N t k - c| ≤
      ∫ u, |site N k * R.w (t,u) - c| * bin N u k ∂(R.q t : Measure ℝ) := by
  rw [← abs_of_nonneg (R.Q_pos ht k).le, ← abs_mul, R.basis_identity ht hi]
  refine abs_integral_le_integral_abs.trans (le_of_eq (integral_congr_ae ?_))
  filter_upwards [R.support t ht] with u hu
  rw [abs_mul,abs_of_nonneg (bin_nonneg hu.1.le hu.2.le N k)]

lemma transfer_sum (g : Test) (N : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hi : Integrable (fun u => R.w (t,u)) (R.q t : Measure ℝ)) :
    (∑ k : Node N, Q R.q N t k * |R.A0 N t k - testValue g t (site N k)|) ≤
      ∫ u, R.loss g N (t,u) ∂(R.q t : Measure ℝ) := by
  unfold loss
  erw [integral_finsetSum Finset.univ (fun (k : Node N) _ =>
    bin_weight_integrable (R.support t ht)
      ((hi.const_mul (site N k)).sub (integrable_const (testValue g t (site N k)))).abs N k)]
  exact Finset.sum_le_sum fun k _ => R.transfer_basis ht hi k _

section One
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {N : ℕ} {U A : E × ℝ → ℝ}

theorem transfer_bound (hN : 0 < N) (h : R.Rows μ N U A) (hm : Measurable U)
    (hi : Integrable A (μ.prod dt₁)) (g : Test) :
    (∫ x, |A x - testValue g x.2 (U x)| ∂μ.prod dt₁) ≤ ∫ z, R.loss g N z ∂R.law := by
  have hg : Integrable (fun x => testValue g x.2 (U x)) (μ.prod dt₁) := by
    apply (integrable_const ‖g‖).mono'
      ((test_cont g).measurable.comp (measurable_snd.prodMk hm)).aestronglyMeasurable
    exact Eventually.of_forall fun x => (Real.norm_eq_abs _).le.trans (test_bound _ _ _)
  have h1 : Integrable (fun x => |A x - testValue g x.2 (U x)|) (μ.prod dt₁) := (hi.sub hg).abs
  have h2 := R.loss_int g hN
  rw [integral_prod_symm _ h1,Measure.integral_compProd h2]
  apply integral_mono_ae h1.integral_prod_right (occ_aggregate (R.loss_meas g N) h2)
  filter_upwards [h,occ_slice R.int,ae_restrict_mem (μ:=volume)
    (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with t ht hs hT
  exact (ht (fun u a => |a - testValue g t u|)).le.trans
    (R.transfer_sum g N (Ioc_subset_Icc_self hT) hs)

end One

/-- Formula (transfer), including an actual limsup rather than just a
bound along a further subsequence. The reference α is u w. -/
theorem transfer {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    {P : (j : ℕ) → Measure (Ω j)} [∀ j, IsProbabilityMeasure (P j)]
    {N : ℕ → ℕ} {U A : (j : ℕ) → Ω j × ℝ → ℝ} (hN : ∀ j, 0 < N j)
    (hn : Tendsto N atTop atTop)
    (h : ∀ j, R.Rows (P j) (N j) (U j) (A j))
    (hm : ∀ j, Measurable (U j)) (hi : ∀ j, Integrable (A j) ((P j).prod dt₁))
    (g : Test) :
    limsup (fun j => ∫ x, |A j x - testValue g x.2 (U j x)| ∂(P j).prod dt₁) atTop ≤
      ∫ z, |z.2 * R.w z - testValue g z.1 z.2| ∂R.law := by
  have hc := R.loss_limit g hN hn
  refine (limsup_le_limsup (Eventually.of_forall fun j =>
    R.transfer_bound (hN j) (h j) (hm j) (hi j) g) ?_ hc.isBoundedUnder_le).trans hc.limsup_eq.le
  exact isCoboundedUnder_le_of_le _ (fun _ => integral_nonneg fun _ => abs_nonneg _)

end Reference
end LSV.RateControl
