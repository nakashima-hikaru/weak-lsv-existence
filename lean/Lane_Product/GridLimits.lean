module

public import Lane_Product.GridPairs
public import Lane_Product.TestedLimits

@[expose] public section

/-!
# §8. The discrete product comparison along a simultaneous limit.

Only the truncated densities min(Qj Fj, Q F) converge in L¹.  We retain
the *untruncated* discrete identities, prove the inequality on nonnegative
spatial tests and pass to the limit. The time endpoints do not need to be
Lebesgue points of any of the fluxes.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace LSV.ProductMeasure
open Forward

variable {Λ q : Measure Point} {v : Point} {s a : ℝ} {k j : ℝ → ℝ}
  {Q F H S p χ r : Point → ℝ} {Qj Fj Hj rj pj Sj Gj : ℕ → Point → ℝ}
  {d : ℕ → ℝ}

/-- Reference convergence, separated from the conditional rows. -/
structure GridFlux (Λ : Measure Point) (Qj Fj Hj : ℕ → Point → ℝ) (Q F H : Point → ℝ)
    (d : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < d i
  mesh : Tendsto d atTop (𝓝 0)
  flux : FluxSequence volume Λ Fj F
  drift : FluxSequence volume Λ Hj H
  energy : ∀ i, Integrable (fun x => Qj i x * Fj i x)
  clip : FluxSequence volume Λ (fun i x => min (Qj i x * Fj i x) (Q x * F x))
    (fun x => Q x * F x)

theorem GridFlux.subseq (h : GridFlux Λ Qj Fj Hj Q F H d)
    {l : ℕ → ℕ} (hl : StrictMono l) : GridFlux Λ (fun i => Qj (l i))
      (fun i => Fj (l i)) (fun i => Hj (l i)) Q F H (fun i => d (l i)) :=
  ⟨fun i => h.pos (l i),h.mesh.comp hl.tendsto_atTop,h.flux.subseq hl,
    h.drift.subseq hl,fun i => h.energy (l i),h.clip.subseq hl⟩

/-- Weak form of the two grid equalities for one strip.
`G` denotes the shifted left cumulative function. -/
def Balance (Q F H r p S G : Point → ℝ) (d : ℝ) (v : Point) (s a : ℝ) : Prop :=
  ∀ k j : ℝ → ℝ, Probe v.2 a k j →
    mass S k s - mass S k v.1 =
      gridRate v.1 s F H p (fun _ => 1) (fun _ => 1) k (dProbe k d) ∧
    gridPair v.1 s (fun x => Q x * F x) (fun x => r x * p x) (fun _ => 1) k =
      (mass (fun x => S x ^ 2) k v.1 - mass (fun x => S x ^ 2) k s)/2 +
        gridRate v.1 s F H p G S k (dProbe k d)

/-- All interval tests on one interior coarse slab. -/
structure GridSlab (Qj Fj Hj rj pj Sj Gj : ℕ → Point → ℝ) (d : ℕ → ℝ)
    (S : Point → ℝ) (ν : Measure Point) (I J : Set ℝ) : Prop where
  bounds : ∀ (v : Point) (s a : ℝ), v.1 < s → Icc v.1 s ⊆ I → 0 < a →
    Icc (v.2-a) (v.2+a) ⊆ J →
    SliceLimit Sj S v.1 s ∧ SliceLimit Gj S v.1 s ∧
    (∀ᶠ i in atTop, Balance (Qj i) (Fj i) (Hj i) (rj i) (pj i) (Sj i) (Gj i)
      (d i) v s a) ∧ DerivativeTest S ν v s a

variable [IsFiniteMeasure Λ]

theorem balance_limit (hf : GridFlux Λ Qj Fj Hj Q F H d)
    (hrj : ∀ i, UnitRow (rj i)) (hpj : ∀ i, UnitRow (pj i)) (hp : UnitRow p)
    (hw : RowWeakStar Λ pj p) (hc : RowWeakStar Λ (fun i x => rj i x * pj i x) χ)
    (ht : v.1 < s) (hS : SliceLimit Sj S v.1 s) (hG : SliceLimit Gj S v.1 s)
    (hb : ∀ᶠ i in atTop, Balance (Qj i) (Fj i) (Hj i) (rj i) (pj i) (Sj i) (Gj i)
      (d i) v s a) :
    PrimitiveTest S (fun x => F x * p x) (fun x => H x * p x) v s a ∧
    ProductTest S (fun x => χ x * (Q x * F x))
      (fun x => F x * p x) (fun x => H x * p x) v s a := by
  have ht₀ : v.1 ∈ Icc v.1 s := ⟨le_rfl,ht.le⟩
  have ht₁ : s ∈ Icc v.1 s := ⟨ht.le,le_rfl⟩
  have h₁ := const_one_slice v.1 s
  constructor
  · intro k j h
    have hm := (hS.mass_limit h ht₁).sub (hS.mass_limit h ht₀)
    have hr := gridRate_limit hf.flux hf.drift hpj hw h₁ h₁ hf.pos hf.mesh h
    have he := tendsto_nhds_unique_of_eventuallyEq hm hr
      (hb.mono fun _ h' => (h' k j h).1)
    rw [he,gridRate_rect h hp h₁.row hf.flux.integrable hf.drift.integrable]
    simp only [one_mul]
  · intro k j h hk
    have hrp := fun i => (hrj i).mul (hpj i)
    have hlo := gridPair_limit hf.clip hrp hc h₁ (probe_constant h)
    have hup := (((hS.square.mass_limit h ht₀).sub (hS.square.mass_limit h ht₁)).div_const 2).add
      (gridRate_limit hf.flux hf.drift hpj hw hG hS hf.pos hf.mesh h)
    rw [← gridPair_plain h,← gridRate_rect h hp hS.row hf.flux.integrable hf.drift.integrable]
    apply le_of_tendsto_of_tendsto hlo hup
    filter_upwards [hb] with i hi
    exact (gridPair_mono (s := s) h hk (hrp i) (hf.clip.each i) (hf.energy i)
      (fun _ => min_le_left _ _)).trans_eq (hi k j h).2

/-- The output hypothesis of `pairedLimits_of_tests` now follows
from the two mesh identities, the weighted path CDFs and their limits. -/
theorem testedLimits_of_grid {ι : Type*} {I J : ι → Set ℝ}
    {C : ι → Point → ℝ} {A B : ι → ℕ → Point → ℝ}
    (hf : GridFlux Λ Qj Fj Hj Q F H d)
    (hrj : ∀ i, UnitRow (rj i)) (hpj : ∀ i, UnitRow (pj i))
    (hs : ∀ l, GridSlab Qj Fj Hj rj pj (A l) (B l) d (C l)
      (q.withDensity (fun x => ENNReal.ofReal (r x))) (I l) (J l)) :
    TestedLimits Λ q Q F H I J C rj pj r := by
  intro l p χ hl hp _ hw hc i v s a hvt hI ha hJ
  obtain ⟨hS,hG,hb,hν⟩ := (hs i).bounds v s a hvt hI ha hJ
  have ht := balance_limit (hf.subseq hl) (fun i => hrj (l i)) (fun i => hpj (l i))
    hp hw hc hvt (hS.subseq hl) (hG.subseq hl) (hl.tendsto_atTop.eventually hb)
  exact ⟨ht.1,ht.2,hν⟩

end LSV.ProductMeasure
