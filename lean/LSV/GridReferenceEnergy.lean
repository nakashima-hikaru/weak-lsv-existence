module

public import LSV.GridEnergy

@[expose] public section

/-!
# §5. Applying the energy inequality to the actual reference coefficients

The time-integrability of each H_k is deduced from that of the total rate.
-/

noncomputable section
open MeasureTheory Set Filter
namespace LSV.BernsteinGrid

def nodes (q : ℝ → ProbabilityMeasure ℝ) (N i : ℕ) (t : ℝ) :=
  mass (q t : Measure ℝ) N i

lemma partial_nodes {q : ℝ → ProbabilityMeasure ℝ} {N k : ℕ} (hk : k ≤ N+1)
    {t : ℝ} (hq : ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Icc (0:ℝ) 1) :
    cumul (nodes q N) k t ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg (fun i _ ↦ mass_nonneg hq N i)
  · have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := mass (q t) N)
      (Finset.range_mono hk) (fun i _ _ ↦ mass_nonneg hq N i)
    rw [mass_sum hq, probReal_univ] at hs
    exact hs

lemma H_nonneg {L : Measure ℝ} [IsFiniteMeasure L]
    (hL : ∀ᵐ u ∂L, u ∈ Icc (0:ℝ) 1) (N k : ℕ) :
    0 ≤ H L N k := mul_nonneg (Nat.cast_nonneg _) (mass_nonneg hL N k)

def totalRate (L : ℝ → Measure ℝ) (t : ℝ) := ∫ u, u ∂L t

theorem reference_energy {q : ℝ → ProbabilityMeasure ℝ} {L : ℝ → Measure ℝ} {T : ℝ}
    (hfp : WeakFP T q L) (hT : 0 ≤ T)
    (hq : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Icc (0:ℝ) 1)
    (hL : ∀ᵐ t ∂volume.restrict (Ioc 0 T), IsFiniteMeasure (L t) ∧
      ∀ᵐ u ∂L t, u ∈ Icc (0:ℝ) 1)
    (hI : IntegrableOn (totalRate L) (Ioc 0 T))
    {N : ℕ} (hN : 2 ≤ N)
    (hM : ∀ k ≤ N, AEStronglyMeasurable (fun t ↦ H (L t) N k)
      (volume.restrict (Ioc 0 T))) :
    IntegrableOn (energyG (nodes q N) (fun t ↦ F (L t) N) N) (Ioc 0 T) ∧
    (∫ t in Ioc 0 T, energyG (nodes q N) (fun t ↦ F (L t) N) N t) ≤
      3/2 + ∫ t in Ioc 0 T, totalRate L t := by
  have hN' : 0 < N := by omega
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hN'
  let C := volume.restrict (Ioc (0:ℝ) T)
  have he : ∀ᵐ t ∂C, (N:ℝ)⁻¹ * (∑ k ∈ Finset.range (N+1), H (L t) N k) =
      totalRate L t := by
    filter_upwards [hL] with t ht
    let := ht.1
    rw [Finset.mul_sum]
    exact H_sum ht.2 hN'
  have hH : ∀ k ≤ N, IntegrableOn (fun t ↦ H (L t) N k) (Ioc 0 T) := by
    intro k hk
    apply (hI.const_mul (N:ℝ)).mono' (hM k hk)
    filter_upwards [hL,he] with t ht h'
    let := ht.1
    rw [Real.norm_eq_abs, abs_of_nonneg (H_nonneg ht.2 N k), ← h', ← mul_assoc,
        mul_inv_cancel₀ hn'.ne', one_mul]
    exact Finset.single_le_sum (f := H (L t) N) (fun i _ ↦ H_nonneg ht.2 N i)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  have ha : ∀ i < N, AbsolutelyContinuousOnInterval (nodes q N i) 0 T :=
    fun i hi ↦ (gridref hfp hL hN hi.le).1
  have hs : ∀ k ≤ N, ∀ t ∈ Icc 0 T, cumul (nodes q N) k t ∈ Icc (0:ℝ) 1 :=
    fun k hk t ht ↦ partial_nodes (Nat.le.step hk) (hq t ht)
  have h0 : ∀ᵐ t ∂C, ∀ k ≤ N, 0 ≤ H (L t) N k := by
    filter_upwards [hL] with t ht
    let := ht.1
    exact fun k _ ↦ H_nonneg ht.2 N k
  have hd : ∀ᵐ t ∂C, ∀ i < N, HasDerivAt (nodes q N i)
      (J (L t) N (i+1) - J (L t) N i) t := by
    rw [ae_all_iff]
    intro i
    by_cases hi : i < N
    · exact (gridref hfp hL hN hi.le).2.mono (fun _ ht _ ↦ ht)
    · exact Eventually.of_forall (fun _ h ↦ (hi h).elim)
  have h := gridEnergyBound (f := fun t ↦ F (L t) N) (h := fun t ↦ H (L t) N)
    hN' hT ha hs hH h0 (hd.mono (fun t ht ↦ ⟨FN _ hN',J0 _ _,ht⟩))
  rw [← integral_const_mul, integral_congr_ae he] at h
  exact h

end LSV.BernsteinGrid
