module

public import Lane_Identification.GridTape
public import Lane_Identification.MovingEndpoint

@[expose] public section

/-!
# §8. Alignment with fixed coarse predictable tests

The exact telescoping identity holds for every path of W, without
regularity between mesh points. The coarse clock integrands are identified
on open-closed fine slots, including the last deterministic endpoint.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open scoped ENNReal BoundedContinuousFunction unitInterval

namespace LSV.Identification

variable {h ρ t T δ κ C : ℝ} {k N r : ℕ}

lemma node_refine (hρ : ρ = node h r) (k : ℕ) : node h (k*r) = node ρ k := by
  simp only [hρ,node,Nat.cast_mul,mul_assoc]

lemma slot_refine (hh : 0 ≤ h) (hρ : ρ = node h r) (hr : 0 < r) (k : ℕ) :
    Lag.B h k ⊆ Lag.B ρ (k/r) := by
  rw [← slot_set,← slot_set,← node_refine hρ,← node_refine hρ]
  apply Ioc_subset_Ioc (node_mono hh (Nat.div_mul_le_self _ _)) (node_mono hh ?_)
  rw [Nat.mul_comm]
  exact Nat.lt_mul_div_succ _ hr

lemma reblock_sum (W G : ℕ → ℝ) (hr : 0 < r) (N : ℕ) :
    (∑ k ∈ Finset.range (N*r), G (k/r) * (W (k+1) - W k)) =
      ∑ i ∈ Finset.range N, G i * (W ((i+1)*r) - W (i*r)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    have hz := Finset.sum_range_sub (fun k => W (N*r+k)) r
    rw [Nat.add_zero] at hz
    rw [Nat.succ_mul, ← hz, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have he : (N*r+j)/r = N := by
      rw [Nat.mul_comm,Nat.mul_add_div hr,Nat.div_eq_of_lt (Finset.mem_range.mp hj),add_zero]
    simp only [he, Nat.add_assoc]

lemma align_dyadic (he : DyadicEnd T t) (n : ℕ) :
    ∀ᶠ j in atTop, ∃ r : ℕ, 0 < r ∧ Lag.mesh t n = node (Lag.mesh T j) r ∧
      2^n * r ≤ 2^j := by
  obtain ⟨l,k,_,hk,hle,rfl⟩ := he
  filter_upwards [eventually_ge_atTop (l+n)] with j hj
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  refine ⟨k*2^d,by positivity,?_,?_⟩
  · unfold Lag.mesh node
    rw [pow_add,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  · rw [pow_add,pow_add,← Nat.mul_assoc,Nat.mul_comm (2^n) k]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)

variable {Ω : Type*} {W : ℝ → Ω → ℝ} {G : ℕ → Ω → ℝ}

def summed (W : ℝ → Ω → ℝ) (G : ℕ → Ω → ℝ) (ρ : ℝ) (N : ℕ) (ω : Ω) :=
  ∑ k ∈ Finset.range N, G k ω * (W (node ρ (k+1)) ω - W (node ρ k) ω)

def tiled (G : ℕ → Ω → ℝ) (ρ : ℝ) (N : ℕ) (p : Ω × ℝ) :=
  stair ρ N (fun k => G k p.1) p.2

lemma reblock_W (hρ : ρ = node h r) (hr : 0 < r) (N : ℕ) (ω : Ω) :
    summed W (fun k => G (k/r)) h (N*r) ω = summed W G ρ N ω := by
  unfold summed
  simpa only [node_refine hρ] using
    reblock_sum (fun k => W (node h k) ω) (fun k => G k ω) hr N

variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ m} {X Y ξ : ℕ → Ω → ℝ} {a : Ω × ℝ → ℝ} {M : Ω → ℝ}

lemma tiled_meas (ρ : ℝ) (hm : ∀ k < N, Measurable (G k)) :
    Measurable (tiled G ρ N) := by
  unfold tiled stair
  refine Finset.measurable_fun_sum _ fun k hk => ?_
  simp only [Set.indicator]
  exact Measurable.ite (measurable_snd (Lag.measurable_B ρ k))
    ((hm k (Finset.mem_range.mp hk)).comp measurable_fst) measurable_const

omit m in
lemma tiled_bound (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hb : ∀ k < N, ∀ ω, |G k ω| ≤ C)
    (p : Ω × ℝ) : |tiled G ρ N p| ≤ C := by
  by_cases hp : p.2 ∈ Lag.span ρ N
  · obtain ⟨j,hj,hp⟩ := Lag.cover hρ _ hp
    unfold tiled
    rw [stair_eq hρ hj hp]
    exact hb _ hj _
  · have hz : tiled G ρ N p = 0 := by
      unfold tiled stair
      apply Finset.sum_eq_zero
      intro k hk
      exact Set.indicator_of_notMem (fun h => hp (Lag.subset hρ (Finset.mem_range.mp hk) h)) _
    simpa only [hz,abs_zero] using hC

lemma tiled_mem (P : Measure Ω) [IsProbabilityMeasure P] (t : ℝ)
    (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hm : ∀ k < N, Measurable (G k))
    (hb : ∀ k < N, ∀ ω, |G k ω| ≤ C) :
    MemLp (tiled G ρ N) 2 (segmentLaw P 0 t) := by
  apply MemLp.of_bound (tiled_meas ρ hm).aestronglyMeasurable C
  exact Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]
    exact tiled_bound hρ hC hb p

omit [IsProbabilityMeasure P] in
lemma tiled_refine (hh : 0 ≤ h) (hρ : ρ = node h r) (hr : 0 < r) (hk : k < N*r) :
    ∀ᵐ p ∂slotLaw P h k, tiled G ρ N p = G (k/r) p.1 := by
  have he : ∀ᵐ p ∂slotLaw P h k, p.2 ∈ Lag.B h k := by
    unfold slotLaw segmentLaw
    rw [slot_set]
    exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (Lag.measurable_B h k))
  filter_upwards [he] with p hp
  exact stair_eq (hρ ▸ node_nonneg hh r) ((Nat.div_lt_iff_lt_mul hr).mpr hk)
    (slot_refine hh hρ hr k hp) (fun j => G j p.1)

theorem FineMoments.test (hd : FineMoments P ℱ X Y ξ a h (N*r) δ κ)
    (hh : 0 ≤ h) (hρ : ρ = node h r) (hr : 0 < r) (ht : node ρ N = t)
    (hm : ∀ j < N, Measurable[ℱ (j*r)] (G j))
    (hb : ∀ j < N, ∀ ω, |G j ω| ≤ C)
    (hC : 0 ≤ C) (hδ : 0 < δ)
    (ha : Integrable a (segmentLaw P 0 t))
    (hn : ∀ᵐ p ∂segmentLaw P 0 t, 0 ≤ a p)
    (hx : ∀ᵐ ω ∂P, (∑ k ∈ Finset.range (N*r), X k ω) = M ω)
    (hy : ∀ᵐ ω ∂P, ∀ k < N*r, Y k ω = W (node h (k+1)) ω - W (node h k) ω) :
    MemLp (fun ω => M ω - summed W G ρ N ω) 2 P ∧
    |(∫ ω, (M ω - summed W G ρ N ω)^2 ∂P) -
       ∫ p, (√(a p) - tiled G ρ N p)^2 ∂segmentLaw P 0 t| ≤
      C*δ*((∫ p, a p ∂segmentLaw P 0 t) + t) + 2*C*√κ*t := by
  let G' := fun k => G (k/r)
  have he : (fun ω => ∑ k ∈ Finset.range (N*r), (X k ω - G' k ω * Y k ω)) =ᵐ[P]
      (fun ω => M ω - summed W G ρ N ω) := by
    filter_upwards [hx,hy] with ω hω hω'
    rw [Finset.sum_sub_distrib,hω,← reblock_W hρ hr]
    apply congrArg (M ω - ·)
    apply Finset.sum_congr rfl
    intro k hk
    rw [hω' k (Finset.mem_range.mp hk)]
  have hm' (k : ℕ) (hk : k < N*r) : Measurable[ℱ k] (G' k) :=
    (hm _ ((Nat.div_lt_iff_lt_mul hr).mpr hk)).mono
      (ℱ.mono (Nat.div_mul_le_self _ _)) le_rfl
  have hb' (k : ℕ) (hk : k < N*r) : ∀ᵐ ω ∂P, |G' k ω| ≤ C :=
    Eventually.of_forall (hb _ ((Nat.div_lt_iff_lt_mul hr).mpr hk))
  have hf := tiled_mem P t (show 0 ≤ ρ by rw [hρ]; exact node_nonneg hh r)
    hC (fun j hj => (hm j hj).mono (ℱ.le _) le_rfl) hb
  have ht' := (node_refine hρ N).trans ht
  refine ⟨(hd.integrable_error hm' hb').ae_eq he,?_⟩
  rw [← integral_congr_ae (show (fun ω => (∑ k ∈ Finset.range (N*r),
    (X k ω - G' k ω * Y k ω))^2) =ᵐ[P] (fun ω => (M ω - summed W G ρ N ω)^2) by
    exact he.mono fun _ hω => congrArg (· ^ 2) hω), ← ht']
  rw [← ht'] at ha hn hf
  exact hd.square hm' hb' hC hh hδ ha hn hf (fun _ hk => tiled_refine hh hρ hr hk)

end LSV.Identification
