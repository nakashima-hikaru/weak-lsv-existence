module

public import Lane_Flux.MarketChart
public import LSV.PathLaw

@[expose] public section

/-!
# §8, equation lambdaPush. Pulling back the reference flux

We identify the Borel measures, not just their total masses. There is no
assumption of finiteness on the unweighted c² occupation. The second
lemma on null sets removes the positive chart factor pointwise.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal Classical
namespace LSV.BernsteinGrid

variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
  {γ : ℝ → ℝ} {S : Basis} {Y : Proc S (Vec d)} {U : Proc S ℝ}
open LSV.Coordinates

def priceChart (z : ST) : ST := (z.1,phi z.2)
def priceBack (z : ST) : ST := (z.1,invPhi z.2)

lemma priceChart_meas : Measurable priceChart :=
  measurable_fst.prodMk (phi_continuous.measurable.comp measurable_snd)

lemma priceBack_meas : Measurable priceBack := by
  have h : Measurable invPhi := by unfold invPhi spot; fun_prop
  exact measurable_fst.prodMk (h.comp measurable_snd)

lemma priceBack_chart (z : ST) : priceBack (priceChart z) = z := by
  simp [priceBack,priceChart,left_inv]

lemma marketChart_map (M : Market D) :
    M.occupationMeasure.map priceChart = marketOcc M := by
  rw [marketOcc_eq,Market.occupationMeasure,occupation,
    Measure.map_map priceChart_meas (measurable_fst.prodMk M.equation.paths.joint)]
  rfl

lemma marketBack_map (M : Market D) :
    (marketOcc M).map priceBack = M.occupationMeasure := by
  rw [← marketChart_map M,Measure.map_map priceBack_meas priceChart_meas,
    show priceBack ∘ priceChart = id from funext priceBack_chart,Measure.map_id]

lemma marketChart_preserves (M : Market D) :
    MeasurePreserving priceChart M.occupationMeasure (marketOcc M) :=
  ⟨priceChart_meas,marketChart_map M⟩

lemma marketBack_preserves (M : Market D) :
    MeasurePreserving priceBack (marketOcc M) M.occupationMeasure :=
  ⟨priceBack_meas,marketBack_map M⟩

lemma marketAlpha_chart (D : Data d r) (z : ST) :
    marketAlpha D (priceChart z) = (phi z.2)^2 * (1-phi z.2) * D.c z ^ 2 :=
  marketAlpha_phi D z.1 z.2

lemma marketAlpha_active (D : Data d r) (z : ST) :
    0 < marketAlpha D (priceChart z) ↔ D.c z ≠ 0 := by
  have hp := mul_pos (sq_pos_of_pos (interior z.2).1) (sub_pos.mpr (interior z.2).2)
  rw [marketAlpha_chart,mul_pos_iff_of_pos_left hp,sq_pos_iff]

theorem lambdaPush (M : Market D) :
    (weighted (marketOcc M) (marketAlpha D)).map priceBack =
      M.occupationMeasure.withDensity
        (fun z ↦ ENNReal.ofReal ((phi z.2)^2 * (1-phi z.2) * D.c z ^ 2)) := by
  ext A hA
  rw [Measure.map_apply priceBack_meas hA,weighted,withDensity_apply _ (priceBack_meas hA),
    withDensity_apply _ hA,← lintegral_indicator (priceBack_meas hA),
    ← lintegral_indicator hA,← marketChart_map M,
    lintegral_map ((marketAlpha_meas D).ennreal_ofReal.indicator (priceBack_meas hA)) priceChart_meas]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ A
  · rw [indicator_of_mem (show priceChart z ∈ priceBack ⁻¹' A by simpa [priceBack_chart] using hz),
      indicator_of_mem hz,marketAlpha_chart]
  · rw [indicator_of_notMem (show priceChart z ∉ priceBack ⁻¹' A by simpa [priceBack_chart] using hz),
      indicator_of_notMem hz]

theorem lambdaPush_ae (M : Market D) {p : ST → Prop} :
    (∀ᵐ z ∂(weighted (marketOcc M) (marketAlpha D)).map priceBack, p z) ↔
      ∀ᵐ z ∂M.weighted, p z := by
  have hm : Measurable (ENNReal.ofReal ∘ marketAlpha D ∘ priceChart) :=
    ((marketAlpha_meas D).comp priceChart_meas).ennreal_ofReal
  have he : (fun z ↦ ENNReal.ofReal ((phi z.2)^2 * (1-phi z.2) * D.c z ^ 2)) =
      ENNReal.ofReal ∘ marketAlpha D ∘ priceChart :=
    funext fun z ↦ congrArg ENNReal.ofReal (marketAlpha_chart D z).symm
  rw [lambdaPush,he,Market.weighted,ae_withDensity_iff hm,
    ae_withDensity_iff (D.cm.pow_const 2).ennreal_ofReal]
  simp only [Function.comp_apply,ENNReal.ofReal_ne_zero_iff,marketAlpha_active,sq_pos_iff]

lemma market_active_ae (M : Market D) :
    ∀ᵐ z ∂M.occupationMeasure, D.c z ≠ 0 → z.1 ∈ M.active := by
  have hp : MeasurableSet {z : ST | D.c z ≠ 0 → z.1 ∈ M.active} :=
    MeasurableSet.imp (measurableSet_eq_fun D.cm measurable_const).compl
      (measurable_fst (measurable_active M))
  have hx := measurable_fst.prodMk M.equation.paths.joint
  rw [Market.occupationMeasure,occupation,ae_map_iff hx.aemeasurable hp,dt]
  have hm : MeasurableSet {z : ℝ × M.S.Ω | D.c (z.1,M.X z.1 z.2) ≠ 0 → z.1 ∈ M.active} :=
    hp.preimage hx
  rw [Measure.ae_prod_iff_ae_ae hm]
  have hT : ∀ᵐ t : ℝ ∂volume, t ≠ D.T := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono Measure.restrict_le_self hT]
    with t ht ht'
  by_cases he : t ∈ M.active
  · exact ae_of_all _ fun _ _ ↦ he
  have hi : (∫⁻ x, ENNReal.ofReal (D.c (t,x)^2) ∂M.μ t) = 0 := by
    apply le_antisymm _ bot_le
    apply not_lt.mp
    exact fun h ↦ he ⟨⟨ht.1,ht.2.lt_of_ne ht'⟩,h⟩
  have hg : Measurable (fun x ↦ ENNReal.ofReal (D.c (t,x)^2)) :=
    ((D.cm.comp (measurable_const.prodMk measurable_id)).pow_const _).ennreal_ofReal
  have h0 := (lintegral_eq_zero_iff hg).mp hi
  have hm : Measurable (M.X t) :=
    M.equation.paths.joint.comp (measurable_const.prodMk measurable_id)
  have hmp : MeasurePreserving (M.X t) M.S.P (M.μ t) := ⟨hm,rfl⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae h0] with ω hω hc
  exact ((ENNReal.ofReal_pos.mpr (sq_pos_iff.mpr hc)).ne' hω).elim

end LSV.BernsteinGrid
