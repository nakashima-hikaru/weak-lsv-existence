module

public import LSV.Statement
public import LSV.Coordinates
public import Lane_Flux.Reference

@[expose] public section

/-!
# §2. Reference market coordinates and the time-space law

The spatial law is constructed as a probability measure for every real
time, but only the true horizon is used in the occupation measure. The
function w is defined everywhere by its zero extension.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement LSV.Coordinates
open scoped ENNReal
namespace LSV.BernsteinGrid

variable {d r : ℕ} {D : Data d r}

def marketU (M : Market D) : Proc M.S ℝ := fun t ω ↦ phi (M.X t ω)

lemma marketU_mem (M : Market D) (t : ℝ) (ω : M.S.Ω) :
    marketU M t ω ∈ Ioo (0:ℝ) 1 := interior _

lemma marketU_paths (M : Market D) :
    Paths M.S D.T (marketU M) (phi D.x₀) := by
  have h := M.equation.paths
  refine ⟨phi_continuous.measurable.comp h.joint,
    fun t ht ↦ phi_continuous.measurable.comp (h.adapted t ht),?_,?_⟩
  · exact h.starts.mono fun _ he ↦ congrArg phi he
  · exact h.paths.mono fun _ hc ↦ phi_continuous.comp_continuousOn hc

lemma slice_joint {Ω : Type*} [MeasurableSpace Ω] {Y : ℝ → Ω → ℝ}
    (hm : Measurable (fun z : ℝ × Ω ↦ Y z.1 z.2)) (t : ℝ) : Measurable (Y t) := by
  have h := hm.comp (show Measurable (Prod.mk t : Ω → ℝ × Ω) from measurable_prodMk_left)
  exact h

lemma marketU_meas (M : Market D) (t : ℝ) : Measurable (marketU M t) :=
  slice_joint (Y := marketU M) (marketU_paths M).joint t

def marketQ (M : Market D) (t : ℝ) : ProbabilityMeasure ℝ :=
  ⟨M.S.P.map (marketU M t),⟨by
    rw [Measure.map_apply (marketU_meas M t) MeasurableSet.univ,preimage_univ,measure_univ]⟩⟩

lemma marketQ_map (M : Market D) (t : ℝ) :
    (marketQ M t : Measure ℝ) = M.S.P.map (marketU M t) := rfl

lemma marketQ_meas (M : Market D) : Measurable (marketQ M) := by
  have h : Measurable (fun t ↦ M.S.P.map (marketU M t)) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [Measure.map_apply (marketU_meas M _) hs]
    exact measurable_measure_prodMk_left ((marketU_paths M).joint hs)
  exact h.subtype_mk

lemma marketQ_support (M : Market D) (t : ℝ) :
    ∀ᵐ u ∂(marketQ M t : Measure ℝ), u ∈ Ioo (0:ℝ) 1 := by
  rw [marketQ_map,ae_map_iff (marketU_meas M t).aemeasurable
    (p := fun u ↦ u ∈ Ioo (0:ℝ) 1) measurableSet_Ioo]
  exact ae_of_all _ (marketU_mem M t)

lemma marketQ_supported (M : Market D) :
    ∀ t ∈ Icc 0 D.T, ∀ᵐ u ∂(marketQ M t : Measure ℝ), u ∈ Ioo (0:ℝ) 1 :=
  fun t _ ↦ marketQ_support M t

abbrev marketOcc (M : Market D) := occ D.T (marketQ M) (marketQ_meas M)

lemma marketOcc_eq (M : Market D) : marketOcc M = occupation M.S D.T (marketU M) := by
  have hm := measurable_fst.prodMk (marketU_paths M).joint
  ext s hs
  rw [marketOcc,occ,Measure.compProd_apply hs,occupation,Measure.map_apply hm hs,
    Measure.prod_apply (hm hs)]
  apply lintegral_congr
  intro t
  change (marketQ M t : Measure ℝ) (Prod.mk t ⁻¹' s) = _
  rw [marketQ_map,Measure.map_apply (marketU_meas M t) (measurable_prodMk_left hs)]
  rfl

lemma marketQ_test (M : Market D) (t : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ u, f u ∂(marketQ M t : Measure ℝ)) =
      ∫ ω, f (marketU M t ω) ∂M.S.P :=
  integral_map (marketU_meas M t).aemeasurable hf.aestronglyMeasurable

def marketWgt (D : Data d r) (z : ST) :=
  if z.2 ∈ Ioo (0:ℝ) 1 then z.2 * (1-z.2) * D.c (z.1,invPhi z.2)^2 else 0

def marketAlpha (D : Data d r) (z : ST) := z.2 * marketWgt D z

lemma marketWgt_meas (D : Data d r) : Measurable (marketWgt D) := by
  have h : Measurable invPhi := by unfold invPhi spot; fun_prop
  apply Measurable.ite (measurable_snd measurableSet_Ioo) _
    measurable_const
  exact (measurable_snd.mul (measurable_const.sub measurable_snd)).mul
    ((D.cm.comp (measurable_fst.prodMk (h.comp measurable_snd))).pow_const 2)

lemma marketWgt_nn (D : Data d r) (z : ST) : 0 ≤ marketWgt D z := by
  unfold marketWgt
  split_ifs with h
  · exact mul_nonneg (mul_nonneg h.1.le (sub_nonneg.mpr h.2.le)) (sq_nonneg _)
  · exact le_rfl

lemma marketAlpha_meas (D : Data d r) : Measurable (marketAlpha D) :=
  measurable_snd.mul (marketWgt_meas _)

lemma marketAlpha_nn (D : Data d r) (z : ST) : 0 ≤ marketAlpha D z := by
  by_cases h : z.2 ∈ Ioo (0:ℝ) 1
  · exact mul_nonneg h.1.le (marketWgt_nn _ _)
  · simp [marketAlpha,marketWgt,h]

lemma marketAlpha_phi (D : Data d r) (t x : ℝ) :
    marketAlpha D (t,phi x) = LSV.Product.alphaInterior (phi x) (D.c (t,x)) := by
  simp only [marketAlpha,marketWgt,interior,ite_true,left_inv,LSV.Product.alphaInterior]
  ring

lemma marketWgt_div (D : Data d r) (z : ST) :
    marketWgt D z = marketAlpha D z / z.2 := by
  by_cases h : z.2 ∈ Ioo (0:ℝ) 1
  · exact (mul_div_cancel_left₀ _ h.1.ne').symm
  · simp [marketAlpha,marketWgt,h]

end LSV.BernsteinGrid
