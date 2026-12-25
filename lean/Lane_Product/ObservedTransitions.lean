module

public import Lane_Product.ObservedPieces
public import Lane_Product.MarkedTransition

@[expose] public section

/-!
# §8. Exact reduction to the actual Poisson transition and the lag.

On open fine intervals the chosen label and block must agree, but this
is required only a.e. At interfaces we use no conditional statement
about the newly chosen label: only the price event is tested.
-/
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace LSV.ProductMeasure.Spread
open BernsteinGrid Coarse RateControl

variable {κ : Type*} {ι : Type} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {N : ℕ} {R : RateControl.Reference} {G : Blocks R N κ ι}
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {v d : Ω × ℝ → ℝ} (H : Observed G P v d)
  {z : ℝ × Ω → ℝ} {r p : ST → ℝ}

/-- All terms in the last line are unmarked. The coarse value enters
through its measurability at the start and constancy on the tested slab. -/
def TransitionPieces (A : Set ℝ) (g : Ω → ℝ) :=
  ∃ (a : ℕ → ℝ) (m : ℕ), Monotone a ∧ A ⊆ Icc (a 0) (a m) ∧
    ∀ i < m, ∀ s t, Icc s t ⊆ A → s < t → a i ≤ s → t ≤ a (i+1) →
    ∃ (u : κ) (K₀ : Ω → Node N) (I : Ω → ι) (past : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := mΩ
      (G.segment u).s ≤ s ∧ t ≤ (G.segment u).b ∧
      (∀ᵐ b ∂volume.restrict (Ioc s t), G.pick b = u ∧ ∀ᵐ w ∂P, H.label (w,b) = I w) ∧
      past ≤ mΩ ∧ Measurable[past] K₀ ∧ Measurable[past] I ∧ Measurable[past] g ∧
      (∀ k i, P.real {w | K₀ w = k ∧ I w = i} = (G.segment u).m k i) ∧
      ∀ b ∈ Icc s t, ∀ k : Node N,
        P[fun w => if H.node (w,b) = k then (1:ℝ) else 0 | past] =ᵐ[P]
          (fun w => (G.segment u).K (I w) (K₀ w) b k)

omit [MeasurableSingletonClass κ] in
theorem marked_of_transition {A : Set ℝ} {g : Ω → ℝ} (hg : UnitRow g)
    (ht : ∀ b ∈ A, ∀ w, z (b,w) = g w) (hp : TransitionPieces H A g) :
    MarkedPieces H A z := by
  obtain ⟨a,m,ha,hcov,hp⟩ := hp
  refine ⟨a,m,ha,hcov,?_⟩
  intro i hi s t hs hst hl hu
  obtain ⟨u,K₀,I,past,h₁,h₂,hv,hle,hK,hI,hg',hN,he⟩ := hp i hi s t hs hst hl hu
  let : MeasurableSpace Ω := mΩ
  let W := markedFlow (G.segment u) P K₀ I g
  have hW (b) (hb : b ∈ Icc s t) :
      MarkedSlice P (fun w => H.node (w,b)) I g W b :=
    markedFlow_identity hle hK hI hg' hg
      (H.know.comp (measurable_id.prodMk (measurable_const (a := b)))) (he b hb)
  refine ⟨u,W,markedFlow_subflow hg hN,h₁,h₂,?_,?_⟩
  · filter_upwards [hv,ae_restrict_mem measurableSet_Ioc] with b hb hb'
    refine ⟨hb.1,?_⟩
    intro i k
    have hb₀ := Ioc_subset_Icc_self hb'
    have hm := (hW b hb₀).mass k i
    rw [hm,observedMass, ← integral_indicator ((hW b hb₀).sets k i),
      ← integral_indicator (atomSet_meas H b k i)]
    apply integral_congr_ae
    filter_upwards [hb.2] with w hw
    by_cases hh : H.node (w,b) = k ∧ I w = i
    · have hh' : w ∈ atomSet H b k i := ⟨hh.1,hw.trans hh.2⟩
      rw [indicator_of_mem hh,indicator_of_mem hh',ht b (hs hb₀)]
    · have hh' : w ∉ atomSet H b k i := fun hn => hh ⟨hn.1,hw.symm.trans hn.2⟩
      rw [indicator_of_notMem hh,indicator_of_notMem hh']
  · intro b hb k
    rw [← (hW b hb).total k]
    simp only [ht b (hs hb)]

end LSV.ProductMeasure.Spread
