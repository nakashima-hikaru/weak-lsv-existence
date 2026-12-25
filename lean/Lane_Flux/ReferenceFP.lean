module

public import Lane_Flux.LiftMean
public import Lane_Flux.Wint
public import PaperLib.Analysis.ODE.Caratheodory

@[expose] public section

/-!
# §2. The weak forward equation, from the actual reference solution

We first obtain an integral equality at every time. At exceptional dates
the weighted kernel below need not be finite, but it is finite for
Lebesgue-a.e. time, exactly as needed by the grid projection.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement LSV.Coordinates
open scoped ENNReal NNReal
namespace LSV.BernsteinGrid

variable {d r : ℕ} {D : Data d r} {f : ℝ → ℝ}

abbrev marketL (M : Market D) := spatialL (marketQ M) (marketWgt D)

lemma gen_continuous (hf : ContDiff ℝ 2 f) : Continuous (gen f) := by
  have h1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have h2 := h1.continuous_deriv le_rfl
  unfold gen
  exact (((continuous_const.mul continuous_id).mul
    (continuous_const.sub continuous_id)).mul h2).sub (continuous_id.mul h1.continuous)

lemma marketQ_zero (M : Market D) (hf : Measurable f) :
    (∫ u, f u ∂(marketQ M 0 : Measure ℝ)) = f (phi D.x₀) := by
  rw [marketQ_test M 0 hf]
  have he : (fun ω ↦ f (marketU M 0 ω)) =ᵐ[M.S.P] (fun _ ↦ f (phi D.x₀)) :=
    (marketU_paths M).starts.mono fun _ hu ↦ congrArg f hu
  rw [integral_congr_ae he,integral_const,probReal_univ,one_smul]

def marketTest (D : Data d r) (f : ℝ → ℝ) (z : ST) := marketWgt D z * gen f z.2

lemma marketTest_meas (D : Data d r) (hf : ContDiff ℝ 2 f) : Measurable (marketTest D f) :=
  (marketWgt_meas D).mul ((gen_continuous hf).measurable.comp measurable_snd)

lemma marketTest_int (M : Market D) (hf : ContDiff ℝ 2 f) :
    Integrable (marketTest D f) (marketOcc M) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((gen_continuous hf).continuousOn (s := Icc 0 1))
  refine (wint M).1.mul_bdd (c := B)
    ((gen_continuous hf).measurable.comp measurable_snd).aestronglyMeasurable ?_
  filter_upwards [occ_support (marketQ_meas M) (marketQ_supported M)] with z hz
  exact hB _ (Ioo_subset_Icc_self hz)

lemma marketTest_at (M : Market D) (f : ℝ → ℝ) (t : ℝ) :
    (∫ u, gen f u ∂marketL M t) = ∫ u, marketTest D f (t,u) ∂(marketQ M t : Measure ℝ) :=
  weighted_integral (slice_meas (marketWgt_meas D) t) (fun u ↦ marketWgt_nn D (t,u)) _

lemma marketTest_rate (M : Market D) (hf : ContDiff ℝ 2 f) :
    IntegrableOn (fun t ↦ ∫ u, gen f u ∂marketL M t) (Icc 0 D.T) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  simp_rw [marketTest_at M f]
  exact occ_aggregate (marketTest_meas D hf) (marketTest_int M hf)

theorem referenceFTC (M : Market D) (hf : ContDiff ℝ 2 f) {t : ℝ} (ht : t ∈ Icc 0 D.T) :
    (∫ u, f u ∂(marketQ M t : Measure ℝ)) =
      f (phi D.x₀) + ∫ s, ∫ u, gen f u ∂marketL M s ∂timeVol t := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous.continuousOn (s := Icc 0 1))
  have hb (s : ℝ) (ω : M.S.Ω) : ‖f (marketU M s ω)‖ ≤ C :=
    hC _ (Ioo_subset_Icc_self (marketU_mem M s ω))
  have hi : Integrable (fun ω ↦ f (marketU M t ω)) M.S.P :=
    Integrable.of_bound (hf.continuous.measurable.comp (marketU_meas M t)).aestronglyMeasurable
      C (ae_of_all _ (hb t))
  have ha := ((marketMap_preserves M).integrable_comp
    (marketTest_meas D hf).aestronglyMeasurable).mpr (marketTest_int M hf)
  have he := lift_mean D.hT.le (reference_test_lift M hf)
    ((marketU_paths M).starts.mono fun _ hu ↦ congrArg f hu)
    (fun s _ ω ↦ (Real.norm_eq_abs _).symm.le.trans (hb s ω)) ht hi ha
  rw [marketQ_test M t hf.continuous.measurable,he]
  refine congrArg (f (phi D.x₀) + ·) (integral_congr_ae (ae_of_all _ fun s ↦ ?_))
  exact ((marketTest_at M f s).trans (marketQ_test M s (slice_meas (marketTest_meas D hf) s))).symm

theorem referenceFP (M : Market D) : WeakFP D.T (marketQ M) (marketL M) := by
  intro f hf
  have h := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := fun t ↦ ∫ u, f u ∂(marketQ M t : Measure ℝ)) D.hT.le (marketTest_rate M hf)).mpr (by
      intro t ht
      rw [intervalIntegral.integral_of_le ht.1,marketQ_zero M hf.continuous.measurable]
      exact referenceFTC M hf ht)
  exact ⟨h.1,ae_mono (Measure.restrict_mono_set volume Ioc_subset_Icc_self) h.2⟩

end LSV.BernsteinGrid
