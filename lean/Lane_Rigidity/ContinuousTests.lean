/-
§8. Construct all three bounded continuous approximants in the
prescribed ranges, including the reference rate when unbounded.
-/
module

public import Lane_Rigidity.TruncatedFactor
public import Lane_Rigidity.DenomApprox
public import Lane_RateUI.Transfer

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology BoundedContinuousFunction unitInterval

namespace LSV.RateApprox
open RateControl Young BernsteinGrid RigidityGrid

variable {X : Type*} [TopologicalSpace X] [NormalSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] [μ.WeaklyRegular] {f : X → ℝ} {K e : ℝ}

theorem exists_box_test (hi : Integrable f μ) (hK : 0 ≤ K)
    (hb : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ K) (he : 0 < e) :
    ∃ g : X →ᵇ ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ K) ∧ (∫ x, |f x - g x| ∂μ) ≤ e := by
  obtain ⟨u,hu,hui⟩ := hi.exists_boundedContinuous_integral_sub_le he
  let v : C(X,ℝ) := ⟨fun x => max 0 (min (u x) K),
    continuous_const.max (u.continuous.min continuous_const)⟩
  have hv (x : X) : 0 ≤ v x ∧ v x ≤ K :=
    ⟨le_max_left _ _,max_le hK (min_le_right _ _)⟩
  let g := BoundedContinuousFunction.mkOfBound v K fun x y =>
    (Real.dist_eq _ _).le.trans (abs_sub_le_window (hv x) (hv y))
  refine ⟨g,hv,le_trans ?_ hu⟩
  apply integral_mono_ae (hi.sub (g.integrable (μ := μ))).abs (hi.sub hui).norm
  filter_upwards [hb] with x hx
  change |f x - max 0 (min (u x) K)| ≤ ‖f x - u x‖
  rw [Real.norm_eq_abs]
  have hm := abs_max_sub_max_le_max 0 (min (f x) K) 0 (min (u x) K)
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg (min (f x) K - min (u x) K))] at hm
  have hs := hm.trans (min_lip (f x) (u x) K)
  rw [min_eq_left hx.2,max_eq_right hx.1] at hs
  exact hs

theorem exists_pos_test (hi : Integrable f μ)
    (hb : ∀ᵐ x ∂μ, 0 ≤ f x) (he : 0 < e) :
    ∃ g : X →ᵇ ℝ, (∀ x, 0 ≤ g x) ∧ (∫ x, |f x - g x| ∂μ) ≤ e := by
  obtain ⟨u,hu,hui⟩ := hi.exists_boundedContinuous_integral_sub_le he
  let v : C(X,ℝ) := ⟨fun x => max 0 (u x),continuous_const.max u.continuous⟩
  have hv (x : X) : 0 ≤ v x ∧ v x ≤ ‖u‖ :=
    ⟨le_max_left _ _,max_le (norm_nonneg _) ((le_abs_self _).trans
      ((Real.norm_eq_abs _).symm.le.trans (u.norm_coe_le_norm x)))⟩
  let g := BoundedContinuousFunction.mkOfBound v ‖u‖ fun x y =>
    (Real.dist_eq _ _).le.trans (abs_sub_le_window (hv x) (hv y))
  refine ⟨g,fun x => (hv x).1,le_trans ?_ hu⟩
  apply integral_mono_ae (hi.sub (g.integrable (μ := μ))).abs (hi.sub hui).norm
  filter_upwards [hb] with x hx
  change |f x - max 0 (u x)| ≤ ‖f x - u x‖
  rw [Real.norm_eq_abs]
  simpa only [sub_self,abs_zero,max_eq_right (abs_nonneg (f x - u x)),max_eq_right hx] using
    abs_max_sub_max_le_max 0 (f x) 0 (u x)

theorem exists_denom_test (R : Reference) {g : ST → ℝ} (hg : Measurable g)
    {δ : ℝ} (hδ : 0 < δ) (he : 0 < e) :
    ∃ b : ST →ᵇ ℝ, (∀ x, 0 ≤ b x ∧ b x ≤ 1 / δ) ∧
      (∫ x, |clippedInv δ (g x) - b x| ∂refFlux R) ≤ e := by
  have hi : Integrable (fun x => clippedInv δ (g x)) (refFlux R) := by
    refine (integrable_const (1 / δ)).mono'
      ((clippedInv_continuous hδ).measurable.comp hg).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_pos (clippedInv_bounds hδ _).1]
    exact (clippedInv_bounds hδ _).2
  exact exists_box_test hi (one_div_pos.mpr hδ).le
    (Eventually.of_forall fun x =>
      ⟨(clippedInv_bounds hδ _).1.le,(clippedInv_bounds hδ _).2⟩) he

theorem exists_rate_test (R : Reference) (he : 0 < e) :
    ∃ k : Test, (∀ t u, 0 ≤ testValue k t u) ∧
      (∫ x, |active R x - testValue k x.1 x.2| ∂R.law) ≤ e := by
  obtain ⟨f,hf,h⟩ := exists_pos_test (active_int R)
    (Eventually.of_forall (active_nonneg R)) he
  let k : Test := ⟨fun y => f (y.1.val,y.2.val),f.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))⟩
  have ht : ∀ᵐ z ∂R.law, z.1 ∈ Icc (0:ℝ) 1 := by
    apply Measure.ae_compProd_of_ae_ae (measurable_fst measurableSet_Icc)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with t hy
    exact Eventually.of_forall fun _ => Ioc_subset_Icc_self hy
  refine ⟨k,fun _ _ => hf _,le_trans (le_of_eq (integral_congr_ae ?_)) h⟩
  filter_upwards [ht,occ_support R.hq R.support] with x hx hy
  simp only [testValue,Set.projIcc_of_mem zero_le_one hx,
    Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hy)]
  rfl

theorem exists_factor_test {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {Q : Measure Z} [IsFiniteMeasure Q] (S : Steps Q) (hK : 0 < K) (he : 0 < e) :
    ∃ c : (Z × ℝ) →ᵇ ℝ, (∀ x, 0 ≤ c x ∧ c x ≤ K) ∧
      (∫ x, |min (S.v x.1 x.2) K - c x| ∂Q.prod dt₁) ≤ e :=
  exists_box_test (trunc_factor_int S hK) hK.le
    (S.positive_v.mono fun _ hx => ⟨le_min hx.le hK.le,min_le_right _ _⟩) he

end LSV.RateApprox
