module

public import Lane_Identification.BoundedEquation
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary

@[expose] public section

/-!
# Preceding-interval averages as Brownian simple holdings

The paper's time variable is real, whereas the imported stochastic
calculus uses nonnegative real time. These conversions preserve the
Lebesgue measure on the exact half-open intervals of either convention.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal

namespace LSV.Identification

lemma timeMeasure_eq_restrict (t : ℝ≥0) : timeMeasure t = nnvolume.restrict (Ioc 0 t) := by
  rw [timeMeasure_def, nnvolume_def]

lemma time_coe (t : ℝ≥0) :
    MeasurePreserving (fun s : ℝ≥0 => (s:ℝ)) (timeMeasure t) (volume.restrict (Ioc 0 (t:ℝ))) := by
  have hc : MeasurePreserving (fun s : ℝ≥0 => (s:ℝ)) nnvolume (volume.restrict (Ici 0)) :=
    ⟨NNReal.continuous_coe.measurable,map_coe_nnvolume⟩
  have hh := hc.restrict_preimage (measurableSet_Ioc (a := 0) (b := (t:ℝ)))
  rw [Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (show Ioc 0 (t:ℝ) ⊆ Ici 0 from fun _ h => h.1.le)] at hh
  rw [timeMeasure_eq_restrict]
  exact hh

lemma time_nn (t : ℝ≥0) :
    MeasurePreserving Real.toNNReal (volume.restrict (Ioc 0 (t:ℝ))) (timeMeasure t) := by
  refine ⟨continuous_real_toNNReal.measurable,?_⟩
  rw [← (time_coe t).map_eq,Measure.map_map continuous_real_toNNReal.measurable
    NNReal.continuous_coe.measurable]
  simp [Function.comp_def,Measure.map_id']

lemma time_integral (f : ℝ → ℝ) (t : ℝ≥0) :
    (∫ s in Ioc 0 t, f s ∂nnvolume) = ∫ s, f s ∂dt t := by
  have ht := time_coe t
  rw [timeMeasure_eq_restrict] at ht
  exact ht.integral_comp
    (NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)) f

variable {Ω : Type} [inst : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 inst} {H W : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}

def realView (H : ℝ≥0 → Ω → ℝ) (ω : Ω) (s : ℝ) : ℝ := H s.toNNReal ω

lemma view_meas (hH : IsStronglyPredictable F H) :
    Measurable (Function.uncurry (realView H)) :=
  (hH.mono F.predictable_le_prod).measurable.comp
    ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst)

lemma view_memLp [IsFiniteMeasure P] (hH : BrownianIntegrable F P H) (t : ℝ≥0) :
    MemLp (Function.uncurry (realView H)) 2 (clock P t) :=
  ((hH.memLp_timeMeasure t).comp_measurePreserving
    ((time_nn t).prod (MeasurePreserving.id P))).comp_measurePreserving
      Measure.measurePreserving_swap

def nnGrid (t : ℝ≥0) (n k : ℕ) : ℝ≥0 := (node (Lag.mesh t n) k).toNNReal

lemma nnGrid_coe (t : ℝ≥0) (n k : ℕ) : (nnGrid t n k : ℝ) = node (Lag.mesh t n) k :=
  Real.coe_toNNReal _ (node_nonneg (by unfold Lag.mesh; positivity) _)

lemma nnGrid_le (t : ℝ≥0) (n : ℕ) {k : ℕ} (hk : k ≤ 2^n) : nnGrid t n k ≤ t := by
  rw [← NNReal.coe_le_coe,nnGrid_coe]
  exact (node_mono (by unfold Lag.mesh; positivity) hk).trans (last_node t n).le

lemma nnGrid_mono (t : ℝ≥0) (n : ℕ) : Monotone (nnGrid t n) :=
  fun _ _ h => Real.toNNReal_mono (node_mono (by unfold Lag.mesh; positivity) h)

def nnHold (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) : ℕ → Ω → ℝ :=
  history (realView H) (Lag.mesh t n)

lemma nnHold_past (hH : IsStronglyPredictable F H) (t : ℝ≥0) (n k : ℕ) :
    StronglyMeasurable[F (nnGrid t n k)] (nnHold H t n k) := by
  let b := nnGrid t n k
  let c (x : ℝ) : Iic b := ⟨min x.toNNReal b,mem_Iic.mpr (min_le_right _ _)⟩
  have hm : Measurable c := (continuous_real_toNNReal.min continuous_const).measurable.subtype_mk
  let Y := fun ω r => H (c r) ω
  have hy : Measurable[(F b).prod (inferInstance : MeasurableSpace ℝ)] (Function.uncurry Y) := by
    let _ : MeasurableSpace Ω := F b
    exact (hH.isStronglyProgressive b).measurable.comp
      ((hm.comp measurable_snd).prodMk measurable_fst)
  have he : nnHold H t n k = history Y (Lag.mesh t n) k := by
    funext ω
    simp only [nnHold,history,meanBefore]
    split_ifs
    · rfl
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have hs : r.toNNReal ≤ b := Real.toNNReal_mono hr.2
    simp only [Y,c,realView,min_eq_left hs]
  rw [he]
  let _ : MeasurableSpace Ω := F b
  exact (history_meas hy _ _).stronglyMeasurable

lemma nnHold_two [IsFiniteMeasure P] (hH : BrownianIntegrable F P H)
    (ht : 0 < t) (n k : ℕ) (hk : k < 2^n) :
    MemLp (nnHold H t n k) 2 P :=
  history_memLp (view_meas hH.isStronglyPredictable) (view_memLp hH t)
    (Lag.mesh_pos (NNReal.coe_pos.mpr ht) n) (last_node _ n).le hk

omit [MeasurableSpace Ω] in
lemma nnHold_value (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (s : ℝ≥0) (ω : Ω) :
    simpleHolding (nnGrid t n) (2^n) (nnHold H t n) s ω =
      delay (realView H) t n ω s := by
  simp only [simpleHolding_def,nnHold,history,delay,Lag.lag,Lag.step,Lag.B]
  apply Finset.sum_congr rfl
  intro k _
  have he : s ∈ Ioc (nnGrid t n k) (nnGrid t n (k+1)) ↔
      (s:ℝ) ∈ Ioc (k * Lag.mesh t n) (((k:ℝ)+1) * Lag.mesh t n) := by
    simp only [mem_Ioc,← NNReal.coe_lt_coe,← NNReal.coe_le_coe,nnGrid_coe,node,Nat.cast_succ]
  simp only [indicator,he]

omit [MeasurableSpace Ω] in
lemma nnGains (H W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) :
    simpleGains (nnGrid t n) (2^n) (nnHold H t n) W t ω =
      itoSum (realView H ω) (realView W ω) t n := by
  simp only [simpleGains_def,itoSum,nnHold,history]
  apply Finset.sum_congr rfl
  intro k hk
  have h := Finset.mem_range.mp hk
  rw [min_eq_left (nnGrid_le t n (Nat.succ_le_of_lt h)),
    min_eq_left (nnGrid_le t n h.le)]
  simp only [nnGrid,node,realView,Lag.mesh,Nat.cast_succ]

theorem nnHold_energy [IsFiniteMeasure P] (hH : BrownianIntegrable F P H) (ht : 0 < t) :
    Tendsto (fun n => eLpNorm (fun p =>
        simpleHolding (nnGrid t n) (2^n) (nnHold H t n) p.1 p.2 - H p.1 p.2) 2
      ((timeMeasure t).prod P)) atTop (𝓝 0) := by
  have ht' := NNReal.coe_pos.mpr ht
  have hm := view_meas hH.isStronglyPredictable
  have hi := view_memLp hH t
  have hd := delay_memLp ht' hm hi
  have hc := delay_cost ht' hm hi
  let f : ℕ → Ω × ℝ → ℝ := fun n => Function.uncurry (delay (realView H) t n) -
    Function.uncurry (realView H)
  have hfi (n) : MemLp (f n) 2 (clock P t) := (hd n).sub hi
  have hfn : Tendsto (fun n => eLpNorm (f n) 2 (clock P t)) atTop (𝓝 0) := by
    apply tendsto_eLpNorm_two_zero_of_tendsto_integral_sq hfi
    simp_rw [fun n => cost_prod (hd n) hi] at hc
    exact hc
  apply hfn.congr'
  refine Eventually.of_forall fun n => ?_
  have hmp : MeasurePreserving (fun p : ℝ≥0 × Ω => (p.2,(p.1:ℝ)))
      ((timeMeasure t).prod P) (clock P t) :=
    Measure.measurePreserving_swap.comp ((time_coe t).prod (MeasurePreserving.id P))
  dsimp only
  rw [← eLpNorm_comp_measurePreserving (hfi n).aestronglyMeasurable hmp]
  congr 1
  funext p
  simp only [nnHold_value,Function.comp_apply,f,Pi.sub_apply,Function.uncurry_apply_pair,
    realView,Real.toNNReal_coe]

def nnSum (H W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) :=
  itoSum (realView H ω) (realView W ω) t n

theorem nnSum_ito [IsFiniteMeasure P] (hW : IsFilteredPreBrownianReal F W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω)) (hH : BrownianIntegrable F P H) (t : ℝ≥0) :
    TendstoInMeasure P (nnSum H W t) atTop (hW.itoIntegral H t) := by
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with he|ht
  · subst t
    have h0 : nnSum H W 0 = fun _ _ => 0 := by funext n ω; simp [nnSum,itoSum_zero]
    rw [h0]
    refine tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) ?_
    filter_upwards [hW.itoIntegral_zero_ae_eq hc hH] with ω hw
    rw [hw]
    exact tendsto_const_nhds
  have h := (hW.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains t
    (fun n => 2^n) (nnGrid t) (fun n => nnHold H t n)
    (fun n => (nnGrid_mono t n).monotoneOn _)
    (fun n k _ => nnHold_past hH.isStronglyPredictable t n k)
    (nnHold_two hH ht) (nnHold_energy hH ht)
  have he (n) : simpleGains (nnGrid t n) (2^n) (nnHold H t n) W t = nnSum H W t n :=
    funext (nnGains H W t n)
  simp_rw [he] at h
  exact tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero h

end LSV.Identification
