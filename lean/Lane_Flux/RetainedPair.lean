module

public import Lane_Flux.PastFields
public import Lane_Product.ActualPair
public import Lane_Rigidity.SampleRow

@[expose] public section

/-!
# §8. Retain both limits on the same sequence
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal Classical unitInterval
namespace LSV.BernsteinGrid

open LSV.Young LSV.GridKernel LSV.Coordinates LSV.Identification
open LSV.RigidityGrid LSV.RateControl LSV.GridStop LSV.RateApprox
open LSV.RateControl.Input

variable {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
  {p : (j : ℕ) → Measure (Ω j)} [∀ j, IsProbabilityMeasure (p j)]
  {ℱ : (j : ℕ) → Filtration I (inferInstance : MeasurableSpace (Ω j))}
  {X : (j : ℕ) → Ω j → SkorokhodD01}
open LSV.ProductMeasure LSV.ProductMeasure.Spread

variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
    {C : Encoding N M} {ν : Joint d r} {f : Feed C} {hT : D.T = 1}
    {κ : ℕ → Type*} [∀ j, Fintype (κ j)] [∀ j, MeasurableSpace (κ j)]
    [∀ j, MeasurableSingletonClass (κ j)]
    {G : ∀ j, LSV.RateControl.Grid (unitReference M hT) j (κ j)}
    {b : (j : ℕ) → Ω j → Trail d r}
    {φ : ℕ → ℕ} {π : Kernel ST V} [IsMarkovKernel π]

lemma retained_row_eq {Z E : Type*} [MeasurableSpace Z] [MeasurableSpace E]
    {Q : Measure Z} (F : Steps Q) (ht : Tendsto φ atTop atTop)
    (P : Measure E) [IsProbabilityMeasure P] (B : E → Z) (U : E × ℝ → ℝ) :
    limitRow (retainedSteps F ht) P B U = limitRow F P B U := rfl

lemma retained_pair_raw
    (A : ∀ j, Chain (G j) (p j) (ℱ j) (X j) f.v (b j))
    (hb : ∀ j, MeasurePreserving (b j) (p j) (C.Q : Measure (Trail d r)))
    (hpast : ChainPast A) (hφ : StrictMono φ) (L : MarketLimit M C (gridLaws p X b φ) ν) :
    ∃ (ψ : ℕ → ℕ) (π : Kernel ST V), StrictMono ψ ∧ IsMarkovKernel π ∧
      Pair (fun j ↦ G (φ (ψ j)))
        (limitRow (retainedSteps f.sequence hφ.tendsto_atTop) (ν : Measure (Sample d r))
          Prod.snd (pathSpot Dyadic.time)) π := by
  have ht := hφ.tendsto_atTop
  exact extract_pair (Q₀:=C.Q) (ν:=ν)
    (Ω:=fun j ↦ Ω (φ j)) (P:=fun j ↦ p (φ j)) (ℱ:=fun j ↦ ℱ (φ j))
    (X:=fun j ↦ X (φ j)) (Y:=fun j ↦ b (φ j))
    (n:=fun j ↦ degree (φ j)) (κ:=fun j ↦ κ (φ j))
    (ι:=fun j ↦ Fin ((φ j+1)^2)) (R:=unitReference M hT) (G:=fun j ↦ G (φ j))
    (fun j ↦ (A (φ j)).dyn) (retainedSteps f.sequence ht)
    (fun j ↦ hb (φ j)) (fun j ↦ (A (φ j)).observed f.known f.pos f.finite)
    (unitReference_fp M hT) (fun j ↦ chain_degree_two (φ j)) (degree_tendsto.comp ht)
    L (fun j ↦ (A (φ j)).observed_price f.known f.pos f.finite)
    (fun m i ↦ ht.eventually (hpast m i))

theorem retained_pair
    (A : ∀ j, Chain (G j) (p j) (ℱ j) (X j) f.v (b j))
    (hb : ∀ j, MeasurePreserving (b j) (p j) (C.Q : Measure (Trail d r)))
    (hpast : ChainPast A) (hφ : StrictMono φ) (L : MarketLimit M C (gridLaws p X b φ) ν) :
    ∃ (θ : ℕ → ℕ) (π : Kernel ST V), StrictMono θ ∧ IsMarkovKernel π ∧
      MarketLimit M C (gridLaws p X b θ) ν ∧
      Pair (fun j ↦ G (θ j)) (realizedRow f ν) π := by
  obtain ⟨ψ,π,hψ,hπ,H⟩ := retained_pair_raw (G:=G) (f:=f) (ν:=ν) A hb hpast hφ L
  rw [retained_row_eq] at H
  refine ⟨φ ∘ ψ,π,hφ.comp hψ,hπ,?_,?_⟩
  · exact ⟨L.weak.comp hψ.tendsto_atTop,fun j ↦ L.fixed _, L.base,
      ContinuousLimit.paths L,L.marginals⟩
  · rw [realizedRow_eq]
    exact H

theorem chains_extract
    (A : ∀ j, Chain (G j) (p j) (ℱ j) (X j) f.v (b j))
    (hb : ∀ j, MeasurePreserving (b j) (p j) (C.Q : Measure (Trail d r)))
    (hg : ChainHistory C p X b) (hpast : ChainPast A) :
    ∃ (ν : Joint d r) (θ : ℕ → ℕ) (π : Kernel ST V),
      StrictMono θ ∧ IsMarkovKernel π ∧
      MarketLimit M C (gridLaws p X b θ) ν ∧ Limit C ν ∧
      Pair (fun j ↦ G (θ j)) (realizedRow f ν) π := by
  obtain ⟨_,_,ν,φ,hφ,L,J,_⟩ := f.extract hT hb A hg
  obtain ⟨θ,π,hθ,hπ,L',H⟩ := retained_pair (ν:=ν) A hb hpast hφ L
  exact ⟨ν,θ,π,hθ,hπ,L',J,H⟩

end LSV.BernsteinGrid
