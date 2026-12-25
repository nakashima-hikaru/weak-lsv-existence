module

public import Lane_Product.CoarseRows
public import Lane_RateUI.Left
public import Lane_Product.CellTransfer

@[expose] public section

/-!
# §8. The coarsely marked block data as finite-state observations.

The two local identities needed from the segment construction are
(1) the marked label/node law in the interior, and (2) only the
marked price law at the endpoints. Different choices of the fine
label on interfaces therefore do not affect the result.
-/
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal unitInterval
namespace LSV.ProductMeasure.Spread
open BernsteinGrid Coarse RateControl

variable {κ : Type*} {ι : Type} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {N : ℕ} {R : RateControl.Reference} {G : Blocks R N κ ι}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {v d : Ω × ℝ → ℝ} (H : Observed G P v d)
  {z : ℝ × Ω → ℝ} {r p : ST → ℝ}
  {X : Ω → SkorokhodD01} {A : Set ℝ}

def MarkedPieces (A : Set ℝ) (z : ℝ × Ω → ℝ) :=
  ∃ (a : ℕ → ℝ) (m : ℕ), Monotone a ∧ A ⊆ Icc (a 0) (a m) ∧
    ∀ i < m, ∀ s t, Icc s t ⊆ A → s < t → a i ≤ s → t ≤ a (i+1) →
    ∃ (u : κ) (W : ι → ℝ → Node N → ℝ),
      Subflow (G.segment u) W ∧ (G.segment u).s ≤ s ∧ t ≤ (G.segment u).b ∧
      (∀ᵐ b ∂volume.restrict (Ioc s t), G.pick b = u ∧
        ∀ i k, W i b k = observedMass H z i b k) ∧
      ∀ b ∈ Icc s t, ∀ k, total W b k = massAt P (fun w => H.node (w,b)) (fun w => z (b,w)) k

omit [MeasurableSingletonClass κ] in
theorem coarse_rows_eq (hz : UnitRow z) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {u : κ} (hp : G.pick t = u) {W : ι → ℝ → Node N → ℝ}
    (hm : ∀ i k, W i t k = observedMass H z i t k) (y : ℝ) :
    coarseR H z (t,y) = nodeRow N (ordinary (G.segment u) W) (t,y) ∧
    coarseP H z (t,y) = nodeRow N (biased (G.segment u) W) (t,y) := by
  by_cases hy : ∃ k ≤ N, y ∈ cell N k
  · obtain ⟨k,hk,hy⟩ := hy
    let l : Node N := ⟨k,Nat.lt_succ_of_le hk⟩
    have h₀ := coarse_on H hz ht l hy
    have he (f : ℝ → Node N → ℝ) : nodeRow N f (t,y) = f t l :=
      (steps_eq _ hk hy).trans (extend_node _ l)
    rw [he,he]
    simpa only [Blocks.block,hp,ordinary,total,biased,Split.weight,hm] using h₀
  · push Not at hy
    simp only [coarseR,coarseP,boundedRow,nodeRow,fun v => steps_zero v hy]
    norm_num

omit [MeasurableSingletonClass κ] in
theorem block_cover {Z : Type*} [MeasurableSpace Z]
    {Y : Ω → Z} {f : ℝ × Z → ℝ} {w : Z → ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hprice : ∀ t : I, ∀ᵐ ω ∂P, X ω t = H.price (ω,t))
    (hw : UnitRow w) (hf : UnitRow f)
    (ha : A ⊆ Ioc 0 1) (he : ∀ b ∈ A, ∀ y, f (b,y) = w y)
    (hp : MarkedPieces H A (mark Y f)) :
    BlockCover Dyadic.time (GridStop.jointLaw P X Y) hw N
      (gridQ 1 R.q N) (gridF 1 R.L N) (gridH 1 R.L N)
      (coarseR H (mark Y f)) (coarseP H (mark Y f)) A := by
  obtain ⟨a,m,hm,hcov,hp⟩ := hp
  refine ⟨a,m,hm,hcov,?_⟩
  intro i hi s t hs hst hl hu
  obtain ⟨u,W,hW,h₁,h₂,hv,hk⟩ := hp i hi s t hs hst hl hu
  refine ⟨ι,inferInstance,G.segment u,W,hW,h₁,h₂,?_,?_⟩
  · filter_upwards [hv,ae_restrict_mem measurableSet_Ioc] with b hb hw'
    have ht := ha (hs (Ioc_subset_Icc_self hw'))
    have hz : UnitRow (mark Y f) :=
      hf.comp (measurable_fst.prodMk (hY.comp measurable_snd))
    have hN := (G.segment u).input.positive_degree
    intro y
    have hq : gridQ 1 R.q N (b,y) = qGrid N (G.segment u).q (b,y) := by
      rw [G.price u]
      exact ext_steps _ ht hN (fun b k => (N:ℝ) * mass (R.q b) N k) y
    have hf' : gridF 1 R.L N (b,y) = fGrid N (G.segment u).L (b,y) := by
      rw [G.flux u]
      exact ext_steps _ ht hN (fun b => F (R.L b) N) y
    have hg : gridH 1 R.L N (b,y) = hGrid N (G.segment u).L (b,y) := by
      rw [G.flux u]
      exact ext_steps _ ht hN (fun b => BernsteinGrid.H (R.L b) N) y
    exact ⟨hq,hf',hg,coarse_rows_eq H hz (Ioc_subset_Icc_self ht) hb.1 hb.2 y⟩
  · intro b hb
    have ht : (Dyadic.time b : ℝ) = b := congrArg Subtype.val
      (projIcc_of_mem zero_le_one (Ioc_subset_Icc_self (ha (hs hb))))
    refine nodeObservation_of_realization hX hY
      (H.know.comp (measurable_id.prodMk (measurable_const (a := b)))) rfl hw _ ?_ ?_
    · simpa only [ht,Observed.price,Function.comp_apply,id_eq] using hprice (Dyadic.time b)
    · intro k
      rw [hk b hb k,massAt]
      simp only [mark,he b (hs hb),Function.comp_apply,id_eq]

end LSV.ProductMeasure.Spread
