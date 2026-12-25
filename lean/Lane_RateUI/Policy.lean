module

public import Lane_RateUI.PastLimit
public import Lane_RateUI.Observation

@[expose] public section

/-! Connection to the segment policy: delayed observations transport centering,
and base history supplies precisely the lagged predictable approximation. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.Glue
open scoped BoundedContinuousFunction
namespace Past

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] (H : Stops Z)

namespace Stops

section Policy

variable {H₀ S ι : Type*} [MeasurableSpace H₀] [MeasurableSpace S] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [Fintype ι] [StandardBorelSpace S] [Nonempty S]
  (p : Policy Z Z H₀ S ι)
  {n : ℕ} {X : Space Z H₀ S → SkorokhodD01}

/-- A concrete discrete immersion input from `LSV.Glue.Policy.full_centered`. -/
theorem policy_grid
    (hx : Measurable X)
    (hs : p.schedule.steps = 2^(n+1))
    (he : ∀ k ≤ 2^(n+1), p.schedule.history k = H.cut (Dyadic.boundary n k))
    (ha : ∀ k ≤ 2^(n+1), ∀ t ≤ Dyadic.boundary n k,
      Measurable[p.past k] (fun w => X w t)) :
    H.atGrid p.schedule.base (jointLaw p.full X Prod.fst) n := by
  intro k hk z hz hc J hJ r Ψ hb
  let t := Dyadic.boundary n k
  let T : Space Z H₀ S → joint Z := fun w => (X w,w.1)
  have ht : Measurable T := hx.prodMk measurable_fst
  have hr : Measurable[p.past k] (fun w : Space Z H₀ S => H.cut t w.1) := by
    dsimp only [t]
    rw [← he k hk]
    exact measurable_fst.comp (comap_measurable (p.observed k))
  have hm : Measurable[p.past k] (H.obs r t ∘ T) := by
    let : MeasurableSpace (Space Z H₀ S) := p.past k
    exact (Measurable.of_eval (fun i => ha k hk _ (min_le_right (r i) t))).prodMk hr
  have hw : Centered p.full (p.observed k) (z ∘ Prod.fst) := by
    apply p.full_centered (hs.symm ▸ hk) hz
    rwa [he k hk]
  have hw' : Centered p.full (H.obs r t ∘ T) (z ∘ Prod.fst) := by
    refine ⟨hw.1,?_⟩
    intro D hD
    obtain ⟨A,hA,heq⟩ := hm hD
    rw [← heq]
    exact hw.2 A hA
  change (∫ w, Ψ (H.obs r t w) * z w.2 ∂p.full.map T) = 0
  rw [integral_map (f:=fun w : joint Z => Ψ (H.obs r t w) * z w.2) ht.aemeasurable
    (((Ψ.continuous.measurable.comp (H.obs_meas r t)).mul
      (hz.comp measurable_snd)).aestronglyMeasurable)]
  exact hw'.weight (hm.mono (measurable_iff_comap_le.mp (p.observed_meas k)) le_rfl)
    Ψ.continuous.measurable hb

end Policy

section History

open LSV.Lag

variable {Ω : Type*} {m : MeasurableSpace Ω} {B : Ω → Z}
  {ℱ : Filtration I m} {v : Z → ℝ → ℝ} {n : ℕ}

omit [BorelSpace Z] [SecondCountableTopology Z] in
/-- For an adapted path functional (in particular v(t,Z)=γ(t)G(t,Y_t) with
exceptional values replaced), every preceding interval is measurable from
the available base path at its right endpoint. -/
theorem lag_history (hv : Measurable (Function.uncurry v))
    (ht : ∀ s t : I, s ≤ t → ∀ z, v (H.cut t z) s = v z s)
    (hb : ∀ k ≤ 2^(n+1), Measurable[ℱ (Dyadic.boundary n k)]
      (H.cut (Dyadic.boundary n k) ∘ B)) :
    Dyadic.History ℱ (v ∘ B) n := by
  intro k hk
  let t := Dyadic.boundary n (k+1)
  refine ⟨v ∘ H.cut t ∘ B,hv.comp (((hb _ hk.le).comp measurable_fst).prodMk measurable_snd),?_⟩
  intro ω s hs
  have h0 : 0 ≤ s := le_trans (mul_nonneg (Nat.cast_nonneg _)
    (mesh_pos zero_lt_one _).le) hs.1.le
  have hst : s ≤ (t:ℝ) := by
    rw [show (t:ℝ) = ((k+1:ℕ):ℝ)*Dyadic.mesh₁ n from Dyadic.boundary_val hk.le,Nat.cast_succ]
    exact hs.2
  exact (ht ⟨s,h0,hst.trans t.property.2⟩ t hst (B ω)).symm

end History
end Stops
end Past
end LSV.RateControl
