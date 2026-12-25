module

public import Lane_Identification.GridErrors

@[expose] public section

/-!
# §8. Recover the fine-cell inputs from the delayed dynamics

The two martingale statements here are those already used by the
tightness argument. The remaining inputs concern only the start sigma
field and the two terminal shocks on each interval.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open scoped ENNReal unitInterval

namespace LSV.Identification

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration I m} {U : Ω → SkorokhodD01} {h δ κ : ℝ} {N k : ℕ}

def stamp (h : ℝ) (k : ℕ) : I := projIcc 0 1 zero_le_one (node h k)

lemma stamp_mono (hh : 0 ≤ h) : Monotone (stamp h) :=
  fun _ _ hj => monotone_projIcc zero_le_one (node_mono hh hj)

lemma coe_stamp (hh : 0 ≤ h) (hN : node h N ≤ 1) (hk : k ≤ N) :
    (stamp h k : ℝ) = node h k := by
  unfold stamp
  rw [projIcc_of_mem zero_le_one ⟨node_nonneg hh k,(node_mono hh hk).trans hN⟩]

def gridPast (ℱ : Filtration I m) (hh : 0 ≤ h) : Filtration ℕ m :=
  ⟨fun j => ℱ (stamp h j), fun _ _ le => ℱ.mono (stamp_mono hh le), fun j => ℱ.le (stamp h j)⟩

def blockInc (M : I → Ω → ℝ) (h : ℝ) (k : ℕ) : Ω → ℝ :=
  M (stamp h (k+1)) - M (stamp h k)

variable [IsProbabilityMeasure P] (D : GridStop.Dynamics P ℱ U)

omit [IsProbabilityMeasure P] in
lemma block_adapted (hh : 0 ≤ h) (k : ℕ) :
    Measurable[gridPast ℱ hh (k+1)] (blockInc D.M h k) :=
  (D.mart.stronglyAdapted _).measurable.sub
    ((D.mart.stronglyAdapted _).measurable.mono
      (ℱ.mono (stamp_mono hh (Nat.le_succ k))) le_rfl)

omit [IsProbabilityMeasure P] in
lemma block_centered (hh : 0 ≤ h) (k : ℕ) :
    P[blockInc D.M h k | gridPast ℱ hh k] =ᵐ[P] 0 := by
  refine (condExp_sub (D.mart.integrable _) (D.mart.integrable _) _).trans ?_
  filter_upwards [D.mart.condExp_ae_eq (stamp_mono hh (Nat.le_succ k)),
    D.mart.condExp_ae_eq (le_refl (stamp h k))] with ω h1 h2
  change P[D.M (stamp h (k+1)) | ℱ (stamp h k)] ω -
    P[D.M (stamp h k) | ℱ (stamp h k)] ω = 0
  rw [h1,h2,sub_self]

lemma block_bracket (hh : 0 ≤ h) (hN : node h N ≤ 1) (hk : k < N) :
    MemLp (blockInc D.M h k) 2 P ∧
      (∫ ω, (blockInc D.M h k ω)^2 ∂P) =
        ∫ p, D.a p.1 p.2 ∂slotLaw P h k := by
  have hs := isFiniteStoppingTimeOn_const ℱ (stamp h k)
  have ht := isFiniteStoppingTimeOn_const ℱ (stamp h (k+1))
  have hst := stamp_mono hh (Nat.le_succ k)
  obtain ⟨hi,he⟩ := GridStop.sample_isometry D.mart D.square hs ht (fun _ => hst)
    (GridStop.sampled_clock_integrable D.integrable_a hs)
    (GridStop.sampled_clock_integrable D.integrable_a ht)
  have hm : Measurable (blockInc D.M h k) := (block_adapted D hh k).mono
    ((gridPast ℱ hh).le _) le_rfl
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi,he.trans ?_⟩
  have ha : Integrable (Function.uncurry D.a) (slotLaw P h k) :=
    D.integrable_a.mono_measure ((slot_mono P hh hk).trans
      (Measure.prod_mono le_rfl <| Measure.restrict_mono_set _ <| Ioc_subset_Ioc_right hN))
  erw [integral_prod _ ha]
  apply integral_congr_ae
  filter_upwards [D.integrable_a.prod_right_ae] with ω hω
  have h1 := GridStop.clock_sub hst (d := D.a ω) hω
  rw [coe_stamp hh hN hk.le,coe_stamp hh hN hk] at h1
  exact h1

/-- The NormalStep estimate is conditional, while (square) uses its
integrated form. Taking the integral needs no independence assumption. -/
lemma coupling_moment {F : MeasurableSpace Ω} (hle : F ≤ m)
    {Y ξ : Ω → ℝ} (hy : MemLp Y 2 P) (hm : Measurable[m] ξ)
    (hi : Integrable (fun ω => (Y ω - ξ ω)^2) P)
    (he : ∀ᵐ ω ∂P, P[fun ω => (Y ω - ξ ω)^2 | F] ω ≤ h*δ^2) :
    MemLp ξ 2 P ∧ (∫ ω, (Y ω - ξ ω)^2 ∂P) ≤ h*δ^2 := by
  have hd : MemLp (Y - ξ) 2 P := (memLp_two_iff_integrable_sq
    (hy.aestronglyMeasurable.sub hm.aestronglyMeasurable)).2 hi
  refine ⟨by simpa using hy.sub hd, ?_⟩
  rw [← integral_condExp hle]
  exact (integral_mono_ae integrable_condExp (integrable_const _) he).trans (by simp)

variable {Y ξ : ℕ → Ω → ℝ}

/-- A direct bridge from §7 Dynamics plus §6 endpoints to the §8 grid
estimate. Conditional means and variances refer only to observed past. -/
theorem fine_of_dynamics (hh : 0 ≤ h) (hN : node h N ≤ 1)
    (hy : ∀ k < N, Measurable[ℱ (stamp h (k+1))] (Y k))
    (hy' : ∀ k < N, MemLp (Y k) 2 P)
    (hc : ∀ k < N, P[Y k | ℱ (stamp h k)] =ᵐ[P] 0)
    (hv : ∀ k < N, P[fun ω => (Y k ω)^2 | ℱ (stamp h k)] =ᵐ[P] fun _ => h)
    (hξ : ∀ k < N, Measurable (ξ k))
    (hi : ∀ k < N, Integrable (fun ω => (Y k ω - ξ k ω)^2) P)
    (he : ∀ k < N, ∀ᵐ ω ∂P, P[fun ω => (Y k ω - ξ k ω)^2 | ℱ (stamp h k)] ω ≤ h*δ^2)
    (hcross : ∀ k < N,
      P[blockInc D.M h k * ξ k | ℱ (stamp h k)] =ᵐ[P]
        P[fun ω => ∫ r in Ioc (node h k) (node h (k+1)),
          activeRoot κ (D.a ω r) | ℱ (stamp h k)]) :
    FineMoments P (gridPast ℱ hh) (blockInc D.M h) Y ξ (Function.uncurry D.a) h N δ κ := by
  have hq (k : ℕ) (hk : k < N) := coupling_moment (ℱ.le (stamp h k))
    (hy' k hk) (hξ k hk) (hi k hk) (he k hk)
  exact ⟨fun k _ => block_adapted D hh k,hy,fun _ hk => (block_bracket D hh hN hk).1,
    hy',fun k hk => (hq k hk).1,fun k _ => block_centered D hh k,hc,
    fun _ hk => (block_bracket D hh hN hk).2,hv,hcross,fun k hk => (hq k hk).2⟩

end LSV.Identification
