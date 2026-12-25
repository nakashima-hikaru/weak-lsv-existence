module

public import Lane_RateUI.GridRates

@[expose] public section

/-! Integrating the predictable coefficients gives adapted processes on
the *whole* tape space. This allows Martingale.congr when two versions
agree only almost surely. No completion before the mesh limit is needed. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.BernsteinGrid

variable {Ω : Type*} {m : MeasurableSpace Ω}

namespace Dyadic

lemma clock_of_initial {f : I → Ω → ℝ} (t : I)
    (h : StronglyMeasurable (fun p : Iic t × Ω => f p.1 p.2)) :
    Measurable (fun ω => clock (fun s => f (Dyadic.time s) ω) t) := by
  let y : ℝ → Iic t := fun s => ⟨min (Dyadic.time s) t,mem_Iic.mpr (min_le_right _ _)⟩
  have hy : Measurable y := (time_meas.min measurable_const).subtype_mk
  let g (s : ℝ) (ω : Ω) := f (y s) ω
  have hg : StronglyMeasurable (Function.uncurry g) :=
    h.comp_measurable ((hy.comp measurable_fst).prodMk measurable_snd)
  have he : (fun ω => clock (fun s => f (Dyadic.time s) ω) t) =
      fun ω => ∫ s in Ioc (0:ℝ) t, g s ω := by
    funext ω
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hst : Dyadic.time s ≤ t :=
      (monotone_projIcc zero_le_one hs.2).trans (time_coe t).le
    exact congrArg (fun u => f u ω) (min_eq_left hst).symm
  rw [he]
  exact (hg.integral_prod_left (μ:=volume.restrict (Ioc (0:ℝ) t))).measurable

lemma clock_meas {ℱ : Filtration I m} {f : I → Ω → ℝ}
    (h : IsStronglyPredictable ℱ f) (t : I) :
    Measurable[ℱ t] (fun ω => clock (fun s => f (Dyadic.time s) ω) t) :=
  clock_of_initial (m:=ℱ t) (f:=f) t (h.isStronglyProgressive t)

end Dyadic

namespace Blocks
variable {κ ι : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {N : ℕ} {R : Reference} {ℱ : Filtration I m} {X : Ω → SkorokhodD01}
  {V : I → Ω → ℝ} (G : Blocks R N κ ι)
  (ha : ∀ t, Measurable[ℱ t] (fun ω => X ω t)) (hv : IsStronglyPredictable ℱ V)

include ha hv

lemma clocks (t : I) :
    Measurable[ℱ t] (fun ω => clock (G.d X V ω) t) ∧
    Measurable[ℱ t] (fun ω => clock (G.a X V ω) t) :=
  ⟨Dyadic.clock_meas (G.rates_pred ha hv).1 t,
    Dyadic.clock_meas (G.rates_pred ha hv).2.1 t⟩

lemma comp_adapted : StronglyAdapted ℱ (G.compensated X V) := by
  intro t
  have h₀ := (ha 0).mono (ℱ.mono (show 0 ≤ t from bot_le)) le_rfl
  exact (((ha t).sub h₀).add (G.clocks ha hv t).1).stronglyMeasurable

lemma square_adapted : StronglyAdapted ℱ (fun t ω =>
    (G.compensated X V t ω)^2 - clock (G.a X V ω) t) := by
  intro t
  exact (((G.comp_adapted ha hv t).measurable.pow_const 2).sub
    (G.clocks ha hv t).2).stronglyMeasurable

end Blocks
end LSV.RateControl
