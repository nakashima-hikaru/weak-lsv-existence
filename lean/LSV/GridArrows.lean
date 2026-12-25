module

public import LSV.GridForward
public import LSV.ArrowMarks

@[expose] public section

/-! # §5. Realization on a finite mark space
Every site offers upward and downward arrows at the prescribed rates.
An arrow offered at another site leaves the state untouched. -/
noncomputable section
open MeasureTheory Filter Set
namespace LSV.BernsteinGrid.Block
open Arrows
variable {ι : Type*} [Fintype ι] {N : ℕ}

abbrev Mark (N : ℕ) := Node N × Bool
abbrev Arrow (N : ℕ) := ℝ × Mark N
abbrev Cloud (N : ℕ) := Sample (Arrow N)

def toNode (l : Node N) (up : Bool) : Node N :=
  if up then ⟨min (l.val+1) N, by omega⟩ else ⟨l.val-1, by omega⟩

def update (e : Arrow N) (k : Node N) := if e.2.1 = k then toNode k e.2.2 else k

theorem update_meas (N : ℕ) :
    Measurable (Function.uncurry (update (N := N))) := by
  let f (z : Mark N × Node N) := if z.1.1 = z.2 then toNode z.2 z.1.2 else z.2
  exact (show Measurable f from Measurable.of_discrete).comp (measurable_fst.snd.prodMk measurable_snd)

def atNode (k₀ : Node N) := node Prod.fst update k₀
def preNode (k₀ : Node N) := left Prod.fst update k₀

theorem atNode_meas (k₀ : Node N) :
    Measurable (Function.uncurry (atNode k₀)) :=
  measurable_node measurable_fst (update_meas N) k₀

theorem preNode_meas (k₀ : Node N) :
    Measurable (Function.uncurry (preNode k₀)) :=
  measurable_left measurable_fst (update_meas N) k₀

theorem preNode_eq (k₀ : Node N) (ω : Cloud N) :
    ∀ᵐ t ∂volume, preNode k₀ ω t = atNode k₀ ω t := by
  have h : ∀ᵐ t : ℝ ∂volume, ∀ i : Fin ω.1, (ω.2 i.val).1 ≠ t := by
    rw [ae_all_iff]
    intro i
    simp [ae_iff]
  exact h.mono (fun _ h' ↦ left_eq_node_of_noHit Prod.fst update k₀ h')

theorem preNode_causal (k₀ : Node N) :
    Causal Prod.fst (fun e ω ↦ preNode k₀ ω e.1) :=
  fun _ _ _ h ↦ left_agree Prod.fst update k₀ h

def delta (e : Arrow N) (k : Node N) := site N (update e k) - site N k

theorem up_move (l : Node N) (h : l.val < N) :
    site N (toNode l true) - site N l = (N:ℝ)⁻¹ := by
  simp [site,toNode,min_eq_left (show l.val+1 ≤ N from h),add_div,one_div]

theorem down_move (l : Node N) (h : 0 < l.val) :
    site N (toNode l false) - site N l = -(N:ℝ)⁻¹ := by
  simp [site,toNode,Nat.cast_sub h,sub_div,one_div]

theorem abs_delta (e : Arrow N) (k : Node N) : |delta e k| ≤ (N:ℝ)⁻¹ := by
  unfold delta update
  split
  · cases hd : e.2.2
    · by_cases hk : 0 < k.val
      · simp [down_move k hk]
      · have e : toNode k false = k := by ext; simp [toNode];omega
        rw [e,sub_self,abs_zero]; positivity
    · by_cases hk : k.val < N
      · rw [up_move k hk];simp
      · have e : toNode k true = k := by ext; simp [toNode];omega
        rw [e,sub_self,abs_zero]; positivity
  · rw [sub_self,abs_zero]; positivity

variable (B : Block ι N)

def marks (i : ι) : Marks (Mark N) where
  s := B.s
  b := B.b
  density m := if m.2 then B.plus m.1 i else B.minus m.1 i
  nn := by rintro ⟨k, _|_⟩ t; exact B.minus_nonneg _ _ _; exact B.plus_nonneg _ _ _
  meas := by rintro ⟨k, _|_⟩; exact B.minus_meas _ _; exact B.plus_meas _ _
  int := by rintro ⟨k, _|_⟩; exact B.minus_int _ _; exact B.plus_int _ _

abbrev law (i : ι) := sample (B.marks i).clock

theorem preNode_ae (i : ι) (k₀ : Node N) (t : ℝ) :
    ∀ᵐ ω ∂B.law i, preNode k₀ ω t = atNode k₀ ω t :=
  (sample_all (B.marks i).clock ((measurableSet_singleton t).compl.preimage measurable_fst)
    ((B.marks i).nonatomic t)).mono fun _ h ↦ left_eq_node_of_noHit Prod.fst update k₀ h

theorem no_ties (i : ι) : ∀ᵐ ω ∂B.law i, DistinctTimes Prod.fst ω :=
  distinct_times _ measurable_fst (B.marks i).nonatomic

theorem begin_node (i : ι) (k₀ : Node N) : ∀ᵐ ω ∂B.law i, atNode k₀ ω B.s = k₀ := by
  filter_upwards [sample_all (B.marks i).clock (measurableSet_Ioc.preimage measurable_fst)
    (B.marks i).inside] with ω h
  unfold atNode node through total
  exact add_eq_left.mpr (Finset.sum_eq_zero (fun j _ ↦ ite_eq_right (h j).1.not_ge))

end LSV.BernsteinGrid.Block
