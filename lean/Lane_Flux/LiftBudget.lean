module

public import Lane_Identification.LiftCalculus
public import Lane_Flux.LocalBudget

@[expose] public section

/-!
# §2. Recovering the compensated process on the finite horizon

The identities here hold simultaneously in all times. This matters for
bounds at localization times. In particular the drift is only assumed
pathwise integrable when extracting the cost bound.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement LSV.Identification
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal
namespace LSV.BernsteinGrid

variable {S : Basis} {T x : ℝ} {X W A H : Proc S ℝ}

lemma lift_compensated (hT : 0 ≤ T) (hX : LiftIto S T X W A H)
    (hx : ∀ᵐ ω ∂S.P, X 0 ω = x) :
    ∃ M : ℝ≥0 → Expanded S → ℝ,
      Locally (fun Z ↦ Martingale Z (productF S T) (productP S)) (productF S T) M (productP S) ∧
      M 0 =ᵐ[productP S] 0 ∧
      ∀ᵐ p ∂productP S, ∀ s : ℝ≥0, (s:ℝ) ≤ T →
        M s p = X s p.1 - x - ∫ a, A a p.1 ∂dt s := by
  obtain ⟨X',A',H',he,heX,heA,_⟩ := hX
  have hw := he.isFilteredPreBrownian
  have hc := he.ae_continuous_W
  have hi := he.locallyBrownianIntegrable_diff
  refine ⟨hw.localItoIntegral H',hw.locally_martingale_localItoIntegral hc hi,
    hw.localItoIntegral_zero_time_ae_eq hc hi,?_⟩
  filter_upwards [he.eq_indist,heX,heA,Measure.quasiMeasurePreserving_fst.ae hx]
    with p hp hpX hpA hp0 s hs
  have hq := hp s
  have hI : (∫ a in Ioc 0 s, A' a p ∂nnvolume) = ∫ a, A a p.1 ∂dt s := by
    rw [← time_integral (fun a ↦ A a p.1) s]
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro t ht
    exact (hpA t).trans (ite_eq_left ((NNReal.coe_le_coe.mpr ht.2).trans hs))
  rw [hpX s,hpX 0,hI] at hq
  simp only [freeze,clamp,NNReal.coe_zero,min_eq_left hT,min_eq_left hs,hp0] at hq
  exact eq_sub_of_add_eq' (by linarith only [hq])

lemma lift_cost (hT : 0 ≤ T) (hX : LiftIto S T X W (fun t ω ↦ -A t ω) H)
    (hx : ∀ᵐ ω ∂S.P, X 0 ω = x) (h0 : 0 ≤ x)
    (hn : ∀ t ∈ Icc 0 T, ∀ ω, 0 ≤ X t ω) (ha : ∀ t ω, 0 ≤ A t ω)
    (hm : Measurable (fun ω ↦ ∫ s, A s ω ∂dt T)) :
    Integrable (fun ω ↦ ∫ s, A s ω ∂dt T) S.P ∧
      (∫ ω, ∫ s, A s ω ∂dt T ∂S.P) ≤ x := by
  obtain ⟨M,hM,hZ,hE⟩ := lift_compensated hT hX hx
  have h := local_nonnegative_budget hM hZ T.toNNReal h0 (by
    filter_upwards [hE] with p hp s hs
    have ht : (s:ℝ) ≤ T := (NNReal.coe_le_coe.mpr hs).trans (Real.coe_toNNReal T hT).le
    rw [hp s ht,integral_neg]
    linarith [hn s ⟨s.coe_nonneg,ht⟩ p.1,
      integral_nonneg (f := fun t ↦ A t p.1) (μ := dt s) (fun t ↦ ha t p.1)])
  let C (ω : S.Ω) := ∫ s, A s ω ∂dt T
  have hle : (∫⁻ ω, ENNReal.ofReal (C ω) ∂S.P) ≤ ENNReal.ofReal x := by
    have he := lintegral_map (μ := productP S) hm.ennreal_ofReal measurable_fst
    rw [productP,Measure.map_fst_prod,measure_univ,one_smul] at he
    change (∫⁻ ω, ENNReal.ofReal (∫ s, A s ω ∂dt T) ∂S.P) ≤ _
    rw [he]
    refine le_trans (lintegral_mono_ae ?_) h
    filter_upwards [hE] with p hp
    apply ENNReal.ofReal_le_ofReal
    rw [hp T.toNNReal (Real.coe_toNNReal T hT).le,Real.coe_toNNReal T hT,integral_neg]
    linarith [hn T ⟨hT,le_rfl⟩ p.1]
  have hc : 0 ≤ᵐ[S.P] C := ae_of_all _ fun ω ↦ integral_nonneg (fun t ↦ ha t ω)
  have hi : Integrable C S.P :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hc).mpr
      (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hc] at hle
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff h0).mp hle⟩

end LSV.BernsteinGrid
