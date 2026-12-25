module

public import LSV.GridProduct

@[expose] public section

/-!
# §5. Integrated reference energy without any density assumption on q

Integrate the exact spatial sum over the N+1 cells. This gives an initial
contribution at most (N+1)/(2N), which is no larger than |[-1,2]|/2.
-/

noncomputable section
open MeasureTheory Set Filter
namespace LSV.BernsteinGrid

def energyD (n : ℕ → ℝ → ℝ) (N : ℕ) (t : ℝ) :=
  ∑ k ∈ Finset.range (N+1), deriv (fun s ↦ cumul n k s ^ 2) t

def energyG (n : ℕ → ℝ → ℝ) (f : ℝ → ℕ → ℝ) (N : ℕ) (t : ℝ) :=
  ∑ k ∈ Finset.range (N+1), n k t * f t k

variable {n : ℕ → ℝ → ℝ} {N : ℕ} {a b : ℝ}

lemma energy_sq_ac (ha : ∀ i < N, AbsolutelyContinuousOnInterval (n i) a b)
    {k : ℕ} (hk : k ≤ N) :
    AbsolutelyContinuousOnInterval (fun s ↦ cumul n k s ^ 2) a b := by
  have h := cumul_ac k (fun i hi ↦ ha i (hi.trans_le hk))
  simpa only [pow_two, Pi.mul_def] using h.mul h

lemma energy_deriv_integral (hab : a ≤ b)
    (ha : ∀ i < N, AbsolutelyContinuousOnInterval (n i) a b)
    (h0 : ∀ k ≤ N, cumul n k a ∈ Icc (0:ℝ) 1) :
    IntegrableOn (energyD n N) (Ioc a b) ∧
    -((N:ℝ)+1) ≤ ∫ t in Ioc a b, energyD n N t := by
  have hi (k) (hk : k ∈ Finset.range (N+1)) :
      IntegrableOn (deriv (fun s ↦ cumul n k s ^ 2)) (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
      (energy_sq_ac ha (Nat.le_of_lt_succ (Finset.mem_range.1 hk))).intervalIntegrable_deriv
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  unfold energyD
  rw [integral_finsetSum _ hi]
  calc
    _ = ∑ _k ∈ Finset.range (N+1), (-1:ℝ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
      rw [← intervalIntegral.integral_of_le hab, (energy_sq_ac ha hk').integral_deriv_eq_sub]
      obtain ⟨h1,h2⟩ := h0 k hk'
      nlinarith [sq_nonneg (cumul n k b)]

lemma energy_bound_point {f h : ℕ → ℝ} {t : ℝ}
    (hf : f N = 0) (h0 : edge N f h 0 = 0)
    (hd : ∀ i < N, HasDerivAt (n i) (edge N f h (i+1) - edge N f h i) t)
    (hs : ∀ k ≤ N, cumul n k t ≤ 1) (hh : ∀ k ≤ N, 0 ≤ h k) :
    N * (∑ k ∈ Finset.range (N+1), n k t * f k) ≤
      -(1/2:ℝ) * energyD n N t + ∑ k ∈ Finset.range (N+1), h k := by
  rw [gridproduct_sum hf h0 hd]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro k hk
  have hk' := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
  exact mul_le_of_le_one_left (hh k hk') (hs k hk')

/-- Time-integrated form. Measurability of H is only needed for the time
integrals. No product integrability of the masses with F is assumed. -/
theorem gridEnergyBound (hN : 0 < N) (hab : a ≤ b)
    (ha : ∀ i < N, AbsolutelyContinuousOnInterval (n i) a b)
    (hs : ∀ k ≤ N, ∀ t ∈ Icc a b, cumul n k t ∈ Icc (0:ℝ) 1)
    {f h : ℝ → ℕ → ℝ}
    (hh : ∀ k ≤ N, IntegrableOn (fun t ↦ h t k) (Ioc a b))
    (hh0 : ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ k ≤ N, 0 ≤ h t k)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc a b), f t N = 0 ∧ edge N (f t) (h t) 0 = 0 ∧
      ∀ i < N, HasDerivAt (n i) (edge N (f t) (h t) (i+1) - edge N (f t) (h t) i) t) :
    IntegrableOn (energyG n f N) (Ioc a b) ∧
    (∫ t in Ioc a b, energyG n f N t) ≤
      3/2 + (N:ℝ)⁻¹ * ∫ t in Ioc a b, ∑ k ∈ Finset.range (N+1), h t k := by
  let C := volume.restrict (Ioc a b)
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  obtain ⟨hD,hT⟩ := energy_deriv_integral hab ha (fun k hk ↦ hs k hk a (left_mem_Icc.2 hab))
  have ht : ∀ᵐ t ∂C, t ∈ Icc a b :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ ht ↦ Ioc_subset_Icc_self ht)
  have hI (k) (hk : k ∈ Finset.range (N+1)) :
      Integrable (fun t ↦ cumul n k t * h t k) C := by
    have hk' := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
    have hS : ContinuousOn (cumul n k) (Ioc a b) :=
      (cumul_ac k (fun i hi ↦ ha i (hi.trans_le hk'))).uniformContinuousOn.continuousOn.mono
        (Ioc_subset_Icc_self.trans Icc_subset_uIcc)
    exact (hh k hk').bdd_mul (hS.aestronglyMeasurable measurableSet_Ioc)
      (ht.mono fun t hw ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hs k hk' t hw).1]
        exact (hs k hk' t hw).2)
  have hp : Integrable (fun t ↦ (N:ℝ) * energyG n f N t) C := by
    apply ((hD.const_mul (-(1/2:ℝ))).add (integrable_finsetSum _ hI)).congr
    filter_upwards [hd] with t hdt
    exact (gridproduct_sum hdt.1 hdt.2.1 hdt.2.2).symm
  have hi : Integrable (energyG n f N) C := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hN'.ne', one_mul] using hp.const_mul (N:ℝ)⁻¹
  refine ⟨hi, ?_⟩
  have hJ : Integrable (fun t ↦ ∑ k ∈ Finset.range (N+1), h t k) C :=
    integrable_finsetSum _ (fun k hk ↦ hh k (Nat.le_of_lt_succ (Finset.mem_range.1 hk)))
  have hu : (∫ t, (N:ℝ) * energyG n f N t ∂C) ≤
      ∫ t, -(1/2:ℝ) * energyD n N t + ∑ k ∈ Finset.range (N+1), h t k ∂C := by
    apply integral_mono_ae hp ((hD.const_mul _).add hJ)
    filter_upwards [hd,hh0,ht] with t hdt h0 hwt
    exact energy_bound_point hdt.1 hdt.2.1 hdt.2.2 (fun k hk ↦ (hs k hk t hwt).2) h0
  rw [integral_const_mul, integral_add (hD.const_mul _) hJ, integral_const_mul] at hu
  apply le_of_mul_le_mul_left _ hN'
  rw [mul_add, ← mul_assoc (N:ℝ) (N:ℝ)⁻¹, mul_inv_cancel₀ hN'.ne', one_mul]
  unfold C at hu
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  linarith

end LSV.BernsteinGrid
