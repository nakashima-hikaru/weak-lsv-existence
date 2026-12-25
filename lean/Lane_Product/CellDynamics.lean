module

public import Lane_Product.GridCells
public import Lane_Product.GridDynamics

@[expose] public section

/-!
# §8. From the actual finite split-edge equation to the grid balances.

No arbitrary integer-valued grid extension is required. Half-open cells
are taken directly from `Lane_Flux`, including both end cells. All fields
may be defined differently off the time strip.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace LSV.ProductMeasure
open Forward BernsteinGrid

variable {N : ℕ} {t s b : ℝ} {q : ℝ → ProbabilityMeasure ℝ} {L : ℝ → Measure ℝ}
  {n R P : ℝ → Node N → ℝ} {Qh Fh Hh r p S G : Point → ℝ}

def nodeRow (N : ℕ) (w : ℝ → Node N → ℝ) (v : Point) :=
  steps N (extend (w v.1)) v.2

/-- The node input on one time interval, allowing exceptional
deterministic times (including fine partition endpoints) in the ODE. -/
structure NodeEvolution (N : ℕ) (L : ℝ → Measure ℝ) (n P : ℝ → Node N → ℝ)
    (t s : ℝ) : Prop where
  ac : ∀ k, AbsolutelyContinuousOnInterval (fun b => n b k) t s
  flow : ∀ᵐ b ∂volume.restrict (Ioc t s), ∀ k : Node N,
    HasDerivAt (fun a => n a k)
      (splitEdge (L b) (P b) (k.val+1) - splitEdge (L b) (P b) k.val) b

/-- The node-to-cell representation. It is stated on full spatial
slices, not pointwise outside a mesh-independent time-null set. -/
structure CellFields (N : ℕ) (q : ℝ → ProbabilityMeasure ℝ) (L : ℝ → Measure ℝ)
    (n R P : ℝ → Node N → ℝ) (Qh Fh Hh r p : Point → ℝ) (t s : ℝ) : Prop where
  node : ∀ᵐ b ∂volume.restrict (Ioc t s), ∀ k, n b k = Q q N b k * R b k
  repr : ∀ᵐ b ∂volume.restrict (Ioc t s), ∀ y,
    Qh (b,y) = qGrid N q (b,y) ∧ Fh (b,y) = fGrid N L (b,y) ∧
    Hh (b,y) = hGrid N L (b,y) ∧ r (b,y) = nodeRow N R (b,y) ∧
    p (b,y) = nodeRow N P (b,y)

theorem step_cell_mass (hN : 0 < N) (hm : ∀ k, n b k = Q q N b k * R b k)
    (y : ℝ) :
    steps N (extend (n b)) y = (N:ℝ)⁻¹ * (qGrid N q (b,y) * nodeRow N R (b,y)) := by
  by_cases h : ∃ k ≤ N, y ∈ cell N k
  · obtain ⟨k,hk,hy⟩ := h
    let i : Node N := ⟨k,Nat.lt_succ_of_le hk⟩
    have he : extend (n b) k = n b i := extend_node _ i
    have hr : extend (R b) k = R b i := extend_node _ i
    simp only [qGrid,spreadMass,nodeRow,fun v => steps_eq v hk hy,he,hr,hm i,Q]
    change mass (q b) N k * R b i = (N:ℝ)⁻¹ * ((N:ℝ) * mass (q b) N k * R b i)
    field_simp
  · push Not at h
    simp [qGrid,spreadMass,nodeRow,fun v => steps_zero v h]

theorem CellFields.rate (h : CellFields N q L n R P Qh Fh Hh r p t s)
    (hN : 0 < N) :
    ∀ᵐ b ∂volume.restrict (Ioc t s), ∀ y,
      steps N (splitEdge (L b) (P b)) y =
      velocity (N:ℝ)⁻¹ Fh Hh p (fun _ => 1) (fun _ => 1) (b,y) := by
  filter_upwards [h.repr] with b hb
  intro y
  let f := fun i => F (L b) N i * extend (P b) i
  have hf : f N = 0 := by simp [f,FN (L b) hN]
  obtain ⟨_,hf₁,hh,_,hp⟩ := hb y
  obtain ⟨_,hf₂,_,_,hp'⟩ := hb (y-(N:ℝ)⁻¹)
  rw [splitEdge,steps_edge hf]
  simp only [velocity,backDiff,one_mul,hf₁,hf₂,hh,hp,hp',fGrid,hGrid,nodeRow,steps_mul]
  rfl

theorem NodeEvolution.dynamics (h : NodeEvolution N L n P t s) (ht : t ≤ s)
    (hN : 0 < N) (c : CellFields N q L n R P Qh Fh Hh r p t s)
    (hS : ∀ b ∈ Icc t s, ∀ y, S (b,y) = cumSlice N (extend (n b)) y)
    (hG : ∀ x : Point, G x = S (x.1,x.2+(N:ℝ)⁻¹)) :
    Dynamics Qh Fh Hh r p S G (N:ℝ)⁻¹ t s := by
  let m := fun i r => extend (n r) i
  have hm (i : ℕ) (hi : i ≤ N) (r : ℝ) : m i r = n r ⟨i,Nat.lt_succ_of_le hi⟩ :=
    extend_node _ ⟨i,Nat.lt_succ_of_le hi⟩
  refine ⟨?_,hG,?_,?_⟩
  · intro y
    apply (cumSlice_ac (N := N) (n := m) _ y).congr
    · rw [uIcc_of_le ht]
      exact fun r hr => (hS r hr y).symm
    · intro i hi
      rw [funext (hm i hi)]
      exact h.ac _
  · filter_upwards [c.node,c.repr,ae_restrict_mem measurableSet_Ioc] with b hb hc hx
    intro y
    have hi := Ioc_subset_Icc_self hx
    rw [hG,hS b hi,hS b hi,cumSlice_jump,(hc y).1,(hc y).2.2.2.1]
    exact step_cell_mass hN hb y
  · have hi : ∀ᵐ b ∂volume.restrict (Ioc t s), b ∈ Ioo t s := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [h.flow,c.rate hN,hi] with b hb hc hx
    intro y
    rw [← hc]
    have hd (i : ℕ) (hi : i ≤ N) : HasDerivAt (m i)
        (splitEdge (L b) (P b) (i+1) - splitEdge (L b) (P b) i) b := by
      rw [funext (hm i hi)]
      exact hb ⟨i,Nat.lt_succ_of_le hi⟩
    apply (cumSlice_deriv (splitEdge_zero _ _) (splitEdge_last _ _ hN) hd y).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with r hr
    exact hS r hr y

end LSV.ProductMeasure
