module

public import Lane_Identification.GridCross

@[expose] public section

/-!
# §8. Orthogonality and the bracket error on a fine grid

The prelimit sigma fields need only be specified at the mesh points.
The cross moments are with the auxiliary terminal variable, not with
the true Brownian increment.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open scoped ENNReal

namespace LSV.Identification

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {a f : Ω × ℝ → ℝ} {C h δ κ t : ℝ} {N k : ℕ}

abbrev slotLaw (P : Measure Ω) (h : ℝ) (k : ℕ) :=
  segmentLaw P (node h k) (node h (k+1))

lemma slot_set (h : ℝ) (k : ℕ) :
    Ioc (node h k) (node h (k+1)) = Lag.B h k := by
  simp [node,Lag.B,Nat.cast_succ]

lemma slot_mono (P : Measure Ω) (hh : 0 ≤ h) (hk : k < N) :
    slotLaw P h k ≤ segmentLaw P 0 (node h N) := by
  unfold slotLaw segmentLaw
  rw [slot_set]
  exact Measure.prod_mono le_rfl (Measure.restrict_mono_set volume (Lag.subset hh hk))

variable [IsProbabilityMeasure P]

lemma slot_sum (hh : 0 ≤ h) (hi : Integrable f (segmentLaw P 0 (node h N))) :
    (∫ p, f p ∂segmentLaw P 0 (node h N)) =
      ∑ k ∈ Finset.range N, ∫ p, f p ∂slotLaw P h k := by
  rw [integral_prod_symm _ hi]
  refine (Lag.partition hh (n := N) (f := fun s => ∫ ω, f (ω,s) ∂P)
    (fun k hk => hi.integral_prod_right.mono_measure
      (Measure.restrict_mono_set volume (Lag.subset hh hk)))).2.trans ?_
  apply Finset.sum_congr rfl
  intro k hk
  rw [integral_prod_symm _ (hi.mono_measure (slot_mono P hh (Finset.mem_range.mp hk)))]
  rw [← slot_set]

variable {ℱ : Filtration ℕ m} {X Y ξ G : ℕ → Ω → ℝ}

/-- Inputs from the two grid martingales, auxiliary cross identity and
normal coupling; no orthogonality or square estimate for a sum is assumed. -/
structure FineMoments (P : Measure Ω) (ℱ : Filtration ℕ m) (X Y ξ : ℕ → Ω → ℝ)
    (a : Ω × ℝ → ℝ) (h : ℝ) (N : ℕ) (δ κ : ℝ) : Prop where
  adaptedX : ∀ k < N, Measurable[ℱ (k+1)] (X k)
  adaptedY : ∀ k < N, Measurable[ℱ (k+1)] (Y k)
  squareX : ∀ k < N, MemLp (X k) 2 P
  squareY : ∀ k < N, MemLp (Y k) 2 P
  squareξ : ∀ k < N, MemLp (ξ k) 2 P
  centerX : ∀ k < N, P[X k | ℱ k] =ᵐ[P] 0
  centerY : ∀ k < N, P[Y k | ℱ k] =ᵐ[P] 0
  bracket : ∀ k < N, (∫ ω, (X k ω)^2 ∂P) = ∫ p, a p ∂slotLaw P h k
  gaussian : ∀ k < N, P[fun ω => (Y k ω)^2 | ℱ k] =ᵐ[P] fun _ => h
  cross : ∀ k < N, P[X k * ξ k | ℱ k] =ᵐ[P]
    P[fun ω => ∫ r in Ioc (node h k) (node h (k+1)), activeRoot κ (a (ω,r)) | ℱ k]
  coupling : ∀ k < N, (∫ ω, (Y k ω - ξ k ω)^2 ∂P) ≤ h * δ^2

lemma cell_orthogonal {V : ℕ → Ω → ℝ}
    (hm : ∀ k < N, Measurable[ℱ (k+1)] (V k))
    (hi : ∀ k < N, MemLp (V k) 2 P) (hc : ∀ k < N, P[V k | ℱ k] =ᵐ[P] 0) :
    (∫ ω, (∑ k ∈ Finset.range N, V k ω)^2 ∂P) =
      ∑ k ∈ Finset.range N, ∫ ω, (V k ω)^2 ∂P := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hle (k : ℕ) (hk : k < n) := Nat.lt_succ_of_lt hk
    have he := ih (fun k hk => hm k (hle k hk)) (fun k hk => hi k (hle k hk))
      (fun k hk => hc k (hle k hk))
    let U : Ω → ℝ := fun ω => ∑ k ∈ Finset.range n, V k ω
    have hu : Measurable[ℱ n] U := Finset.measurable_fun_sum _ fun k hk =>
      (hm k (hle k (Finset.mem_range.mp hk))).mono (ℱ.mono (Finset.mem_range.mp hk)) le_rfl
    have hiu : MemLp U 2 P := memLp_finsetSum _ fun k hk => hi k (hle k (Finset.mem_range.mp hk))
    have hv := hi n (Nat.lt_succ_self n)
    have hp : Integrable (U * V n) P := hiu.integrable_mul hv
    have hc' : (∫ ω, (U * V n) ω ∂P) = 0 := by
      rw [← integral_condExp (ℱ.le n),integral_congr_ae
        (condExp_mul_of_stronglyMeasurable_left hu.stronglyMeasurable hp (hv.integrable (by norm_num)))]
      have h0 : U * P[V n | ℱ n] =ᵐ[P] 0 := by
        filter_upwards [hc n (Nat.lt_succ_self n)] with ω hω
        simp only [Pi.mul_apply,hω,Pi.zero_apply,mul_zero]
      rw [integral_congr_ae h0]
      simp
    simp_rw [Finset.sum_range_succ]
    change (∫ ω, (U ω + V n ω)^2 ∂P) = _
    simp_rw [add_sq,mul_assoc]
    erw [integral_add (hiu.integrable_sq.add (hp.const_mul 2)) hv.integrable_sq,
      integral_add hiu.integrable_sq (hp.const_mul 2), integral_const_mul,hc',mul_zero,add_zero]
    exact congrArg (· + ∫ ω, V n ω ^ 2 ∂P) he

lemma FineMoments.orthogonal (hd : FineMoments P ℱ X Y ξ a h N δ κ)
    (hm : ∀ k < N, Measurable[ℱ k] (G k))
    (hb : ∀ k < N, ∀ᵐ ω ∂P, |G k ω| ≤ C) :
    (∫ ω, (∑ k ∈ Finset.range N, (X k ω - G k ω * Y k ω))^2 ∂P) =
      ∑ k ∈ Finset.range N, ∫ ω, (X k ω - G k ω * Y k ω)^2 ∂P := by
  have hp (k : ℕ) (hk : k < N) : MemLp (G k * Y k) 2 P :=
    bounded_predictable_mul ((hm k hk).mono (ℱ.le _) le_rfl).aestronglyMeasurable (hb k hk)
      (hd.squareY k hk)
  apply cell_orthogonal (ℱ := ℱ) (V := fun k => X k - G k * Y k)
    (fun k hk => (hd.adaptedX k hk).sub
      (((hm k hk).mono (ℱ.mono (Nat.le_succ k)) le_rfl).mul (hd.adaptedY k hk)))
    (fun k hk => (hd.squareX k hk).sub (hp k hk))
  intro k hk
  have h1 := (hp k hk).integrable (by norm_num)
  have h2 := condExp_mul_of_stronglyMeasurable_left (hm k hk).stronglyMeasurable h1
    ((hd.squareY k hk).integrable (by norm_num))
  filter_upwards [condExp_sub ((hd.squareX k hk).integrable (by norm_num)) h1 (ℱ k),
    h2,hd.centerX k hk,hd.centerY k hk] with ω he ha hx hy
  simp only [he,Pi.sub_apply,ha,Pi.mul_apply,hx,hy,Pi.zero_apply,mul_zero,sub_zero]

omit [IsProbabilityMeasure P] in
lemma FineMoments.integrable_error (hd : FineMoments P ℱ X Y ξ a h N δ κ)
    (hm : ∀ k < N, Measurable[ℱ k] (G k))
    (hb : ∀ k < N, ∀ᵐ ω ∂P, |G k ω| ≤ C) :
    MemLp (fun ω => ∑ k ∈ Finset.range N, (X k ω - G k ω * Y k ω)) 2 P :=
  memLp_finsetSum _ (f := fun k ω => X k ω - G k ω * Y k ω) fun k hk =>
    (hd.squareX k (Finset.mem_range.mp hk)).sub
      (bounded_predictable_mul ((hm k (Finset.mem_range.mp hk)).mono
        (ℱ.le _) le_rfl).aestronglyMeasurable (hb k (Finset.mem_range.mp hk))
        (hd.squareY k (Finset.mem_range.mp hk)))

/-- Quantified form of (square), before sending either cutoff to zero.
`f` is a process given by the left sample `G k` on slot `k`; specifying it
up to a.e. equality lets one pass directly to any coarser aligned grid. -/
theorem FineMoments.square (hd : FineMoments P ℱ X Y ξ a h N δ κ)
    (hm : ∀ k < N, Measurable[ℱ k] (G k))
    (hb : ∀ k < N, ∀ᵐ ω ∂P, |G k ω| ≤ C)
    (hC : 0 ≤ C) (hh : 0 ≤ h) (hδ : 0 < δ)
    (ha : Integrable a (segmentLaw P 0 (node h N)))
    (hn : ∀ᵐ p ∂segmentLaw P 0 (node h N), 0 ≤ a p)
    (hf : MemLp f 2 (segmentLaw P 0 (node h N)))
    (he : ∀ k < N, ∀ᵐ p ∂slotLaw P h k, f p = G k p.1) :
    |(∫ ω, (∑ k ∈ Finset.range N, (X k ω - G k ω * Y k ω))^2 ∂P) -
       ∫ p, (√(a p) - f p)^2 ∂segmentLaw P 0 (node h N)| ≤
      C*δ*((∫ p, a p ∂segmentLaw P 0 (node h N)) + node h N) + 2*C*√κ*node h N := by
  have hi : Integrable (fun p => (√(a p) - f p)^2) (segmentLaw P 0 (node h N)) :=
    ((mem_root ha hn).sub hf).integrable_sq
  rw [hd.orthogonal hm hb,slot_sum hh hi,← Finset.sum_sub_distrib,slot_sum hh ha]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  let b (k : ℕ) := C*δ*((∫ p, a p ∂slotLaw P h k) + h) + 2*C*√κ*h
  apply le_trans (b := ∑ k ∈ Finset.range N, b k)
  · apply Finset.sum_le_sum
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hw : node h (k+1) - node h k = h := by rw [node_succ,add_sub_cancel_left]
    have hs : node h k ≤ node h (k+1) := node_mono hh (Nat.le_succ k)
    have he' : (∫ p, (√(a p) - f p)^2 ∂slotLaw P h k) =
        ∫ p, (√(a p) - G k p.1)^2 ∂slotLaw P h k := by
      apply integral_congr_ae
      filter_upwards [he k hk'] with p hp
      rw [hp]
    rw [he']
    have hd' := segment_square (ℱ.le k) (hm k hk') hC (hb k hk') hs
      (ha.mono_measure (slot_mono P hh hk')) (ae_mono (slot_mono P hh hk') hn)
      (hd.squareX k hk') (hd.squareY k hk') (hd.squareξ k hk') (hd.bracket k hk')
      (by rw [hw]; exact hd.gaussian k hk') (hd.cross k hk') hδ
      (by rw [hw]; exact hd.coupling k hk')
    rw [hw] at hd'
    exact hd'
  · unfold b node
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib, Finset.sum_const,
      Finset.sum_const, Finset.card_range,nsmul_eq_mul,nsmul_eq_mul]
    exact le_of_eq (by ring)

end LSV.Identification
