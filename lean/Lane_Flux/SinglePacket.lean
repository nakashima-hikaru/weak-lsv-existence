module

public import Lane_Flux.RereadGrid
public import Lane_Identification.GridToSquare
public import Lane_RateUI.Schedule

@[expose] public section

/-!
# §8. Packet assembly for a single actual chain

The predictable left node is replaced by the realized node only under
the product occupation. Nothing is changed at an observation or a jump.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal Classical unitInterval
namespace LSV.BernsteinGrid

open LSV.Young LSV.GridKernel LSV.Coordinates LSV.Identification
open LSV.RigidityGrid LSV.RateControl LSV.GridStop LSV.RateApprox
open LSV.RateControl.Input

variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
    {C : Encoding N M} {ν : Joint d r} {f : Feed C} {Vj : ℕ → Joint d r}
open LSV.RateControl.Dyadic

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {R : Reference} {n : ℕ} {G : LSV.RateControl.Grid R n κ}
    {E : Type*} [m : MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
    {L : Filtration I m} {u : E → SkorokhodD01} {b : E → Trail d r}

lemma chain_bracket_read (H : Chain G P L u f.v b) :
    Function.uncurry H.dyn.a =ᵐ[P.prod dt₁]
      fun w ↦ (1 - stateRead (gridSample u b) w + (degree n:ℝ)⁻¹) *
        Function.uncurry H.dyn.d w := by
  filter_upwards [prior_current (degree n) P H.path H.adapted,
    Measure.quasiMeasurePreserving_fst.ae H.sites] with w hp hw
  have he : site (degree n) (prior (degree n) u (Dyadic.time w.2) w.1) =
      stateRead (gridSample u b) w := by
    rw [hp]
    exact decode_mem (c:=fun k : Node (degree n) => site (degree n) k) 0 (hw _)
  change (1 - site (degree n) (prior (degree n) u (Dyadic.time w.2) w.1) +
    (degree n:ℝ)⁻¹) * H.dyn.d w.1 w.2 = _
  rw [he]
  rfl

lemma chain_factor_adapted
    (hb : ∀ k ≤ 2^(n+1), Measurable[L (boundary n k)]
      ((hist d r).cut (boundary n k) ∘ b)) (i : ℕ) (hi : i < 2^(n+1)) :
    Measurable[L (stamp (mesh₁ n) i)]
      (fun ω ↦ factorRead r (node (mesh₁ n) i) (baseRead (gridSample u b) ω)) := by
  have h := (factorRead_cont d r (node (mesh₁ n) i)).measurable.comp (hb i hi.le)
  have he : factorRead r (node (mesh₁ n) i) ∘ ((hist d r).cut (boundary n i) ∘ b) =
      fun ω ↦ factorRead r (node (mesh₁ n) i) (baseRead (gridSample u b) ω) := by
    funext ω
    change (b ω (min (boundary n i) (boundary n i))).1 = (b ω (boundary n i)).1
    rw [min_self]
  rw [he] at h
  exact h

theorem chain_packet (H : Chain G P L u f.v b)
    (hb : ∀ k ≤ 2^(n+1), Measurable[L (boundary n k)]
      ((hist d r).cut (boundary n k) ∘ b))
    {δ cutoff : ℝ} {Z ξ : ℕ → E → ℝ} (hκ : cutoff ≤ δ^2)
    (hz : ∀ᵐ ω ∂P, ∀ i < 2^(n+1),
      Z i ω = dep D.ρ (boundary n (i+1)) (b ω) - dep D.ρ (boundary n i) (b ω))
    (hm : FineMoments P (gridPast L (LSV.Lag.mesh_pos zero_lt_one (n+1)).le)
      (blockInc H.dyn.M (mesh₁ n)) Z ξ (Function.uncurry H.dyn.a)
      (mesh₁ n) (2^(n+1)) δ cutoff) :
    GridPacket P (gridSample u b) (Function.uncurry H.dyn.d)
      (factorRead r) (driverRead d D.ρ) (degree n) (n+1) δ :=
  ⟨L,H.dyn,Z,ξ,cutoff,hκ,EventuallyEq.rfl,chain_bracket_read (f:=f) H,
    chain_factor_adapted (u:=u) hb,hz,hm⟩

end LSV.BernsteinGrid
