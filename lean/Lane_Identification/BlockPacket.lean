module

public import Lane_Identification.PhysicalRow

@[expose] public section

/-!
# §8. Fine moments at the actual policies of the prescribed dyadic depth
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open scoped ENNReal BoundedContinuousFunction unitInterval

namespace LSV.Identification

open Glue BernsteinGrid RateControl RateControl.Dyadic

variable {Z E H : Type*} [MeasurableSpace Z] [MeasurableSpace E] [MeasurableSpace H]
    {n : ℕ} {δ : ℝ} {R : Reference} (p : ChainPolicy Z E H n)

variable {ℱ : Filtration I (inferInstance : MeasurableSpace (Space Z H (Block.Segment (degree n))))}
    {X : Space Z H (Block.Segment (degree n)) → SkorokhodD01}

/-- The full list of prelimit moments from the segment laws.
The two pathwise identifications below are just the raw finite-jump chart
and its variance field; no mixed moment is assumed. -/
theorem fine_of_pieces (L : Pieces R n) (D : GridStop.Dynamics p.full ℱ X)
    (hc : RowTolerance n δ)
    (hlen : 2^(n+1) ≤ p.schedule.steps)
    (hp : ∀ i : Cell n, p.family i = (L.segment i).rows (cutoff_pos n))
    (hpast : ∀ k ≤ 2^(n+1), ℱ (boundary n k) = p.past k)
    (hm : ∀ i : Cell n, ∀ᵐ ω ∂p.full,
      D.M (boundary n (i.val+1)) ω - D.M (boundary n i) ω =
        (L.segment i).Mrow (p.row i ω).2 (p.row i ω).1 (L.segment i).b (ω.2.2 i).1)
    (ha : ∀ i : Cell n, ∀ᵐ ω ∂p.full,
      ∀ᵐ s ∂volume.restrict (Ioc (L.segment i).s (L.segment i).b),
        D.a ω s = (L.segment i).variance (p.row i ω).2 (p.row i ω).1 (ω.2.2 i).1 s) :
    FineMoments p.full (gridPast ℱ (Lag.mesh_pos zero_lt_one (n+1)).le)
      (blockInc D.M (mesh₁ n)) (segmentShock p (mesh₁ n)) p.increment
      (Function.uncurry D.a) (mesh₁ n) (2^(n+1)) δ (degree n : ℝ)⁻¹ := by
  refine fine_of_policy p D (Lag.mesh_pos zero_lt_one (n+1)).le (last_node 1 (n+1)).le
    hlen (fun k hk => (hpast k hk.le).le) ?_ ?_ ?_
  · intro k hk
    change Measurable[ℱ (boundary n (k+1))] (p.Z k)
    rw [hpast (k+1) hk]
    exact policy_Z_known p k
  · intro k hk
    exact row_error p hc L ⟨k,hk⟩ (hk.trans_le hlen) (hp ⟨k,hk⟩)
  · intro k hk
    exact row_cross p L ⟨k,hk⟩ (hk.trans_le hlen) (hp ⟨k,hk⟩) (Δ := blockInc D.M (mesh₁ n) k)
      (a := D.a) (hm ⟨k,hk⟩) (ha ⟨k,hk⟩)

lemma grid_precision (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, RowTolerance n δ ∧ (degree n : ℝ)⁻¹ ≤ δ^2 :=
  (row_tolerance hδ).and (cutoff_tends.eventually_le_const (pow_pos hδ 2))

end LSV.Identification
