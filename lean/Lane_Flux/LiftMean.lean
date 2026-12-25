module

public import Lane_Flux.LiftBudget
public import Lane_Flux.Reference

@[expose] public section

/-!
# §2. Expectation of a bounded process with an integrable drift

The first bound is simultaneous in time and so applies to every reducing
sequence of the local martingale. Integrability is only needed on [0,T].
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement LSV.Identification
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal
namespace LSV.BernsteinGrid

variable {S : Basis} {T x C t : ℝ} {X W A H : Proc S ℝ}

lemma lift_mean (hT : 0 ≤ T) (hX : LiftIto S T X W A H)
    (hx : ∀ᵐ ω ∂S.P, X 0 ω = x) (hb : ∀ s ∈ Icc 0 T, ∀ ω, |X s ω| ≤ C)
    (ht : t ∈ Icc 0 T) (hi : Integrable (X t) S.P)
    (ha : Integrable (fun z : ℝ × S.Ω ↦ A z.1 z.2) ((timeVol T).prod S.P)) :
    (∫ ω, X t ω ∂S.P) = x + ∫ s, ∫ ω, A s ω ∂S.P ∂timeVol t := by
  obtain ⟨M,hM,hZ,hE⟩ := lift_compensated hT hX hx
  let B (ω : S.Ω) := C + |x| + ∫ s, |A s ω| ∂timeVol T
  have hB : Integrable B S.P := (integrable_const _).add ha.abs.integral_prod_right
  have hz := local_mean_zero hM hZ t.toNNReal (hB.comp_fst stdWienerInfinitePi) (by
    filter_upwards [hE,Measure.quasiMeasurePreserving_fst.ae ha.prod_left_ae] with p hp hp' s hs
    have hsT : (s:ℝ) ≤ T :=
      ((NNReal.coe_le_coe.mpr hs).trans (Real.coe_toNNReal _ ht.1).le).trans ht.2
    rw [hp s hsT]
    refine (abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add_left (hb s ⟨s.coe_nonneg,hsT⟩ p.1) |x|))
      (abs_integral_le_integral_abs.trans ?_))
    exact integral_mono_measure (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right hsT))
      (ae_of_all _ fun _ ↦ abs_nonneg _) hp'.abs)
  have he : M t.toNNReal =ᵐ[productP S]
      (fun p ↦ X t p.1 - x - ∫ s, A s p.1 ∂timeVol t) := by
    filter_upwards [hE] with p hp
    rw [hp _ ((Real.coe_toNNReal _ ht.1).le.trans ht.2),Real.coe_toNNReal _ ht.1]
    rfl
  have hai : Integrable (fun z : ℝ × S.Ω ↦ A z.1 z.2) ((timeVol t).prod S.P) :=
    ha.mono_measure (Measure.prod_mono
      (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right ht.2)) le_rfl)
  rw [integral_congr_ae he,productP,
    integral_fun_fst (fun ω ↦ X t ω - x - ∫ s, A s ω ∂timeVol t),
    probReal_univ,one_smul,integral_sub (f := fun ω ↦ X t ω - x)
      (g := fun ω ↦ ∫ s, A s ω ∂timeVol t) (hi.sub (integrable_const x)) hai.integral_prod_right,
    integral_sub hi (integrable_const x),integral_const,probReal_univ,one_smul,
    ← integral_integral_swap (f := A) hai] at hz
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp hz)

end LSV.BernsteinGrid
