module

public import LSV.GridForward
public import Lane_Flux.Reference

@[expose] public section

/-!
# §5. From integrability of the weighted reference occupation to the fixed-label block

No per-node rate assumption is left: `w ∈ L¹(q)` supplies the
measurability and integrability needed by the finite ODE.
-/

noncomputable section
open MeasureTheory Filter Set
namespace LSV.BernsteinGrid
open Split
variable {ι : Type*} [Fintype ι] {N : ℕ} {q : ℝ → ProbabilityMeasure ℝ}
  {T s b : ℝ} {w : ST → ℝ}

theorem weighted_input {hq : Measurable q}
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w (occ T q hq))
    (hfp : WeakFP T q (spatialL q w)) (hN : 2 ≤ N) :
    Input q (spatialL q w) T N :=
  ⟨hN,hfp,hs,spatialL_good hs hm hw hi,rate_int hs hm hw hi,
    fun k _ ↦ (H_meas hq hm hw N k).aestronglyMeasurable⟩

theorem weighted_block {hq : Measurable q}
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (hm : Measurable w) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w (occ T q hq))
    (hfp : WeakFP T q (spatialL q w)) (hN : 2 ≤ N)
    (ha : 0 ≤ s) (hab : s ≤ b) (hb : b ≤ T)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (i₀ : ι)
    {m : Node N → ι → ℝ} (hp : 0 ≤ m) (hcol : ∀ k, ∑ i, m k i = Q q N s k) :
    ∃ B : Block ι N, B.q = q ∧ B.L = spatialL q w ∧ B.T = T ∧
      B.s = s ∧ B.b = b ∧ B.v = v ∧ B.m = m ∧
      (∀ n', Solves v (D (spatialL q w) N) (Q q N) s b m n' → EqOn n' B.n (Icc s b)) ∧
      (∀ i, Forward (B.generator i) s b (fun k ↦ m k i) (B.slice i)) ∧
      (∀ k i, Measurable (B.speed k i)) ∧ Measurable B.intensity ∧
      Integrable B.intensity ∧
      ∀ᵐ t ∂volume.restrict (Icc s b), ∀ k, ∑ i, B.n t k i * B.speed k i t =
        (N:ℝ)⁻¹ * H (spatialL q w t) N k := by
  let P := weighted_input hs hm hw hi hfp hN
  let B := Block.create P ha hab hb hv i₀ hp hcol
  exact ⟨B,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    (P.grid_exists ha hab hb hv i₀ hp hcol).choose_spec.2,
    B.linear_forward,B.speed_meas,B.intensity_meas,B.intensity_integrable,B.projection_ae⟩

end LSV.BernsteinGrid
