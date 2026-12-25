module

public import Lane_Product.MovingProbes

@[expose] public section

/-!
# §8. Integrated test functionals on complete grid strips.

`gridPair` is written with whole-space integration to allow moving
spatial tests; `gridPair_rect` returns to the compact rectangle when
the test vanishes outside its limiting spatial interval.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace LSV.ProductMeasure
open Forward

variable {Λ : Measure Point} {v : Point} {t s a : ℝ} {k j : ℝ → ℝ}
  {F H r p G : Point → ℝ} {Fj Hj pj Gj Sj : ℕ → Point → ℝ}

def gridPair (t s : ℝ) (F p G : Point → ℝ) (k : ℝ → ℝ) :=
  ∫ x, F x * (multiplier t s G k x * p x)

def gridRate (t s : ℝ) (F H p G' G : Point → ℝ) (k j : ℝ → ℝ) :=
  -gridPair t s F p G' j + gridPair t s H p G k

theorem gridPair_strip (t s : ℝ) (F p G : Point → ℝ) (k : ℝ → ℝ) :
    gridPair t s F p G k =
    ∫ x in strip t s, G x * ((F x * p x) * k x.2) := by
  rw [← integral_indicator (show MeasurableSet (strip t s) from
    measurableSet_Ioc.prod MeasurableSet.univ)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x.1 ∈ Ioc t s <;> simp [indicator,strip,hx,multiplier]; ring

theorem gridPair_rect (hv : ∀ y, a ≤ |y-v.2| → k y = 0) :
    gridPair v.1 s F p G k = ∫ x in rect v s a, G x * ((F x * p x) * k x.2) := by
  rw [gridPair_strip]
  have hs : rect v s a ⊆ strip v.1 s := fun _ hx => ⟨hx.1,mem_univ _⟩
  rw [← Measure.restrict_restrict_of_subset (μ := volume) hs]
  apply Eq.symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [ae_restrict_mem (show MeasurableSet (strip v.1 s) from
    measurableSet_Ioc.prod MeasurableSet.univ)] with z hz hn
  have h : a ≤ |z.2-v.2| := le_of_not_ge fun hle =>
    hn ⟨hz.1,⟨by linarith [(abs_le.mp hle).1],by linarith [(abs_le.mp hle).2]⟩⟩
  simp [hv _ h]

theorem gridPair_plain (q : Probe v.2 a k j) :
    gridPair v.1 s F p (fun _ => 1) k =
      ∫ x in rect v s a, k x.2 * (p x * F x) := by
  rw [gridPair_rect (v := v) (a := a) (fun y h => (q.support y h).1)]
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

theorem gridPair_mono (q : Probe v.2 a k j) (hk : ∀ y, 0 ≤ k y)
    (hp : UnitRow p) (iF : Integrable F) (iH : Integrable H) (hle : F ≤ H) :
    gridPair v.1 s F p (fun _ => 1) k ≤ gridPair v.1 s H p (fun _ => 1) k := by
  rw [gridPair_plain q,gridPair_plain q]
  refine integral_mono (slice_mul q.continuous (hp.mul_left iF).integrableOn)
    (slice_mul q.continuous (hp.mul_left iH).integrableOn) ?_
  intro x
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hle x) (hp.bound x).1) (hk _)

theorem gridRate_rect (q : Probe v.2 a k j)
    (hp : UnitRow p) (hG : UnitRow G) (iF : Integrable F) (iH : Integrable H) :
    gridRate v.1 s F H p G G k j =
      ∫ z in rect v s a, G z * rate (fun x => F x * p x) (fun x => H x * p x) k j z := by
  have ii (f : Point → ℝ) (i : Integrable f) (l : ℝ → ℝ) (hl : Continuous l) :
      IntegrableOn (fun z => G z * ((f z * p z) * l z.2)) (rect v s a) := by
    apply hG.mul_left
    exact (slice_mul hl (hp.mul_right i).integrableOn).congr
      (Eventually.of_forall fun _ => mul_comm _ _)
  erw [gridRate,gridPair_rect (v := v) (a := a) (fun y h => (q.support y h).2),
    gridPair_rect (v := v) (a := a) (fun y h => (q.support y h).1),
    ← integral_neg,← integral_add (ii F iF _ q.cont).neg (ii H iH _ q.continuous)]
  exact integral_congr_ae (Eventually.of_forall fun _ => by simp only [rate, Pi.neg_apply]; ring)

theorem gridPair_limit [IsFiniteMeasure Λ] (hf : FluxSequence volume Λ Fj F)
    (hp : ∀ i, UnitRow (pj i)) (hw : RowWeakStar Λ pj p)
    (hG : SliceLimit Gj G t s) {kj : ℕ → ℝ → ℝ}
    (hk : ∃ L, MovingTest volume kj k L) :
    Tendsto (fun i => gridPair t s (Fj i) (pj i) (Gj i) (kj i)) atTop
      (𝓝 (gridPair t s F p G k)) := by
  obtain ⟨L,hL⟩ := hk
  exact flux_test_limit hf (hG.moving hL) hp hw

theorem gridRate_limit [IsFiniteMeasure Λ] (hf : FluxSequence volume Λ Fj F)
    (hh : FluxSequence volume Λ Hj H)
    (hp : ∀ i, UnitRow (pj i)) (hw : RowWeakStar Λ pj p)
    (hG' : SliceLimit Sj G t s) (hG : SliceLimit Gj G t s)
    {d : ℕ → ℝ} (hd : ∀ i, 0 < d i) (hd₀ : Tendsto d atTop (𝓝 0))
    {u : ℝ} (q : Probe u a k j) :
    Tendsto (fun i => gridRate t s (Fj i) (Hj i) (pj i) (Sj i) (Gj i)
      k (dProbe k (d i))) atTop (𝓝 (gridRate t s F H p G G k j)) :=
  (gridPair_limit hf hp hw hG' (probe_increment q hd hd₀)).neg.add
    (gridPair_limit hh hp hw hG (probe_constant q))

end LSV.ProductMeasure
