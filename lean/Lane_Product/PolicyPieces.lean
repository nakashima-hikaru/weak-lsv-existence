module

public import Lane_Product.PolicyTransition
public import Lane_Product.DyadicPast

@[expose] public section

/-!
# §8. Conditional transition pieces from a final joined tape law.

The left endpoints require only a price observation, not the label
of the segment just entering or leaving its cell.
-/
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal unitInterval
namespace LSV.ProductMeasure.Spread
open BernsteinGrid BernsteinGrid.Block Glue RateControl
open Statement Identification RateControl.Input RateControl.Dyadic

variable {d r : ℕ} {D : Data d r} {N : Factor D} {M : Market D}
  {C : RateControl.Input.Encoding N M} (V : RateControl.Input.Feed C)
  {hT : D.T = 1} {n : ℕ} {R : RateControl.Reference}
  (L : Pieces R n)
  (p : Policy (Trail d r) (Trail d r) (Node (degree n))
    (Segment (degree n)) (Node (degree n) × Fin ((n+1)^2)))

theorem policy_pieces
    {u a : Space (Trail d r) (Node (degree n)) (Segment (degree n)) × ℝ → ℝ}
    (W : Observed L.grid p.full u a)
    (he : p.schedule = C.schedule hT n)
    {κ : ℝ} {hκ : 0 < κ}
    (hr : ∀ l : Cell n, p.family l = (L.segment l).rows hκ)
    (hm : ∀ l : Cell n, ∀ k i, p.full.real {w | p.row l w = (k,i)} = (L.segment l).m k i)
    (hx : ∀ l : Cell n, ∀ t ∈ Icc (boundary n l) (boundary n (l.val+1)),
      ∀ᵐ w ∂p.full, W.node (w,t) = atNode (p.row l w).1 (w.2.2 l).1 t)
    (hz : ∀ l : Cell n, ∀ t ∈ Ioc (boundary n l) (boundary n (l.val+1)),
      ∀ᵐ w ∂p.full, W.label (w,t) = (p.row l w).2)
    {m : ℕ} (hmn : m ≤ n+1) (i : Fin (2^m)) :
    TransitionPieces W (openCell 1 m i) (lagValue V.v m i ∘ Prod.fst) := by
  refine ⟨fun l => (boundary n l : ℝ),2^(n+1),
    fun _ _ hab => RateControl.Input.time_order n hab,?_,?_⟩
  · change openCell 1 m i ⊆ Icc (boundary n 0 : ℝ) (boundary n (2^(n+1)) : ℝ)
    rw [boundary_zero,boundary_last]
    exact (openCell_time zero_le_one m i).trans Ioc_subset_Icc_self
  intro l hl s t hs hst ha hb
  let b : Cell n := ⟨l,hl⟩
  have ht := hs (left_mem_Icc.mpr hst.le)
  have hme := lag_known V p he hmn i hl (lt_trans ht.1 (hst.trans_le hb))
  have h₀ : l < p.schedule.steps := by rw [he];exact hl
  have hp := Branch.row_past p l
  refine ⟨b,fun w => (p.row l w).1,fun w => (p.row l w).2,p.past l,
    (L.left b).le.trans ha,hb.trans (L.right b).ge,?_,Branch.past_le p l,
    hp.fst,hp.snd,hme,?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    let y : I := ⟨v,Ioc_subset_Icc_self (openCell_time zero_le_one m i (hs (Ioc_subset_Icc_self hv)))⟩
    have hy : y ∈ Ioc (boundary n b) (boundary n (b.val+1)) :=
      ⟨ha.trans_lt hv.1,hv.2.trans hb⟩
    refine ⟨?_,hz b y hy⟩
    change which n (Dyadic.time y) = b
    rw [time_coe,which_eq b hy]
  · intro k j
    refine Eq.trans ?_ (hm b k j)
    congr 1
    ext w
    exact ⟨fun hw => Prod.ext hw.1 hw.2,
      fun hw => ⟨congrArg Prod.fst hw,congrArg Prod.snd hw⟩⟩
  · intro v hv k
    let y : I := ⟨v,Ioc_subset_Icc_self (openCell_time zero_le_one m i (hs hv))⟩
    have hy : y ∈ Icc (boundary n b) (boundary n (b.val+1)) :=
      ⟨ha.trans hv.1,hv.2.trans hb⟩
    exact segment_transition p h₀ (hr b) (hx b y hy) k

end LSV.ProductMeasure.Spread
