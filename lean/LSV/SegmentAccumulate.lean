module

public import LSV.SegmentSuccessive

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
namespace LSV.Glue
variable {T Ω : Type*} [LinearOrder T] [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration T m}

theorem accumulate (d : ℕ → T) (n : ℕ)
    (hs : ∀ i j, i < j → j ≤ n → d i < d j)
    {X C : ℕ → T → Ω → ℝ}
    (h : ∀ l < n, SquarePieces (X l) (C l) ℱ P)
    (h0 : ∀ l < n, ∀ t, t ≤ d l → X l t = 0)
    (h1 : ∀ l < n, ∀ s t, d (l+1) ≤ s → s ≤ t → X l s = X l t) :
    SquarePieces (fun t ω ↦ ∑ l ∈ Finset.range n, X l t ω)
      (fun t ω ↦ ∑ l ∈ Finset.range n, C l t ω) ℱ P := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    refine ⟨martingale_zero ℝ ℱ P, ?_,fun _ ↦ by simp⟩
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
    exact martingale_zero ℝ ℱ P
  | succ n ih =>
    have hp := ih (fun i j hij hj ↦ hs i j hij (hj.trans n.le_succ))
      (fun l hl ↦ h l (hl.trans n.lt_succ_self))
      (fun l hl ↦ h0 l (hl.trans n.lt_succ_self))
      (fun l hl ↦ h1 l (hl.trans n.lt_succ_self))
    simp only [Finset.sum_range_succ]
    refine hp.combine (h n n.lt_succ_self) (d n) ?_ (h0 n n.lt_succ_self)
    intro s t hds hst
    funext ω
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln := Finset.mem_range.mp hl
    have ha : d (l+1) ≤ d n := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hln) with he|he
      · rw [show l+1=n from he]
      · exact (hs _ _ he n.le_succ).le
    exact congrFun (h1 l (hln.trans n.lt_succ_self) _ _ (ha.trans hds) hst) ω

end LSV.Glue
