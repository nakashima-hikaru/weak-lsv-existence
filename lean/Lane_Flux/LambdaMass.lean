module

public import Lane_Flux.ReferenceFP
public import Lane_Flux.GridConv

@[expose] public section

/-!
# §2. Exact total reference mass and its §5 grid versions

The total mass is computed from the prescribed market, not imposed as
an extra constraint on the space-time measure.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement LSV.Coordinates
open scoped ENNReal NNReal
namespace LSV.BernsteinGrid

variable {d r : ℕ} {D : Data d r}

lemma marketL_good (M : Market D) :
    ∀ᵐ t ∂timeVol D.T, IsFiniteMeasure (marketL M t) ∧
      ∀ᵐ u ∂marketL M t, u ∈ Icc (0:ℝ) 1 :=
  spatialL_good (marketQ_supported M) (marketWgt_meas D) (marketWgt_nn D) (wint M).1

lemma marketAlpha_int (M : Market D) :
    Integrable (marketAlpha D) (marketOcc M) := by
  have h : Integrable (fun z ↦ marketWgt D z * z.2) (marketOcc M) := by
    refine (wint M).1.mul_bdd (c := 1) measurable_snd.aestronglyMeasurable ?_
    filter_upwards [occ_support (marketQ_meas M) (marketQ_supported M)] with z hz
    rw [Real.norm_eq_abs,abs_of_pos hz.1]
    exact hz.2.le
  exact h.congr (ae_of_all _ fun _ ↦ mul_comm _ _)

lemma marketAlpha_rate (M : Market D) :
    (∫ z, marketAlpha D z ∂marketOcc M) = ∫ t, totalRate (marketL M) t ∂timeVol D.T := by
  rw [Measure.integral_compProd (marketAlpha_int M)]
  apply integral_congr_ae
  filter_upwards with t
  unfold totalRate marketL spatialL
  rw [weighted_integral (slice_meas (marketWgt_meas D) t) (fun u ↦ marketWgt_nn D (t,u))]
  exact integral_congr_ae (ae_of_all _ fun u ↦ mul_comm u (marketWgt D (t,u)))

lemma gen_identity : gen id = (fun u ↦ -u) := by
  funext u
  simp [gen]

lemma marketRate_FTC (M : Market D) {t : ℝ} (ht : t ∈ Icc 0 D.T) :
    (∫ s, totalRate (marketL M) s ∂timeVol t) =
      phi D.x₀ - ∫ ω, marketU M t ω ∂M.S.P := by
  have he := referenceFTC M (f := id) contDiff_id ht
  rw [marketQ_test M t measurable_id] at he
  simp only [gen_identity,id_eq,integral_neg (fun u : ℝ ↦ u)] at he
  rw [integral_neg] at he
  unfold totalRate
  linarith only [he]

theorem lambdaMass (M : Market D) :
    (∫ z, marketAlpha D z ∂marketOcc M) =
      phi D.x₀ - ∫ ω, marketU M D.T ω ∂M.S.P ∧
    (∫ z, marketAlpha D z ∂marketOcc M) ≤ 1 := by
  rw [marketAlpha_rate M,marketRate_FTC M (right_mem_Icc.mpr D.hT.le)]
  refine ⟨rfl,le_trans (sub_le_self _ ?_) (interior D.x₀).2.le⟩
  exact integral_nonneg (fun ω ↦ (marketU_mem M D.T ω).1.le)

lemma marketEnergyCap_le (M : Market D) :
    energyCap D.T (marketQ M) (marketWgt D) ≤ 5/2 := by
  have h := (lambdaMass M).2
  rw [marketAlpha_rate M] at h
  change 3/2 + (∫ t, totalRate (marketL M) t ∂timeVol D.T) ≤ _
  linarith only [h]

lemma hGrid_mass {T : ℝ} {q : ℝ → ProbabilityMeasure ℝ} {w : ST → ℝ} {hq : Measurable q}
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w (occ T q hq))
    {N : ℕ} (hN : 0 < N) :
    (∫ z, hGrid N (spatialL q w) z ∂spreadRect T) =
      ∫ t, totalRate (spatialL q w) t ∂timeVol T := by
  rw [integral_prod _ (hGrid_int hs hm hw hi hN)]
  apply integral_congr_ae
  filter_upwards [spatialL_good hs hm hw hi] with t ht
  let := ht.1
  exact (steps_integral hN _).trans (H_sum ht.2 hN)

theorem marketGrid_mass (M : Market D) {N : ℕ} (hN : 0 < N) :
    (∫ z, hGrid N (marketL M) z ∂spreadRect D.T) =
      phi D.x₀ - ∫ ω, marketU M D.T ω ∂M.S.P :=
  (hGrid_mass (marketQ_supported M) (marketWgt_meas D) (marketWgt_nn D) (wint M).1 hN).trans
    (marketRate_FTC M (right_mem_Icc.mpr D.hT.le))

end LSV.BernsteinGrid
