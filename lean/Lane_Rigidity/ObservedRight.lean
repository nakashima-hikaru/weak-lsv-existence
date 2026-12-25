/-
Section 8. Derive simultaneous weak-star compactness of the biased
rows from the actual observations. No topology on the base,
no uniform bound on factor values, and no integrability of the
target over the product. The drift UI is proved from §7.
-/
module

public import Lane_Rigidity.MarkExtract
public import Lane_Rigidity.MarkCell
public import Lane_RateUI.UniformTests

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology unitInterval

namespace LSV.GridKernel
open Young BernsteinGrid RigidityGrid RateControl RateApprox GridStop ProductMeasure

variable {Z : Type*} [MeasurableSpace Z] {qZ : Measure Z} [IsFiniteMeasure qZ]
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    {p : (j : ℕ) → Measure (Ω j)} [∀ j, IsProbabilityMeasure (p j)]
    {ℱ : (j : ℕ) → Filtration I (inferInstance : MeasurableSpace (Ω j))}
    {X : (j : ℕ) → Ω j → SkorokhodD01}
    {B : (j : ℕ) → Ω j → Z}
    {κ ι : ℕ → Type*} [∀ j, Fintype (κ j)] [∀ j, MeasurableSpace (κ j)]
    [∀ j, MeasurableSingletonClass (κ j)] [∀ j, Fintype (ι j)]
    [∀ j, MeasurableSpace (ι j)] [∀ j, MeasurableSingletonClass (ι j)]
    {R : Reference} {n : ℕ → ℕ} {G : ∀ j, Blocks R (n j) (κ j) (ι j)}
    (Dyn : ∀ j, Dynamics (p j) (ℱ j) (X j)) (S : Steps qZ)
    (hb : ∀ j, MeasurePreserving (B j) (p j) qZ)
    (W : ∀ j, Observed (G j) (p j) (stepAt S j (B j)) (Function.uncurry (Dyn j).d))
    (hfp : WeakFP 1 R.q R.L) (hN : ∀ j, 0 < n j) (hn : Tendsto n atTop atTop)

include hb W hfp hN hn

theorem observed_tight :
    MarkTight (refFlux R) (fun j => biasKernel (row (G j))) := by
  have hui := (R.rates Dyn S hb hN (fun j => (W j).rows)
    (fun j => (W j).means (step_integrable S j (hb j)) (Dyn j).integrable_d)).1
  intro ε he
  obtain ⟨K,hK,hui'⟩ := testUI Dyn hui (ε/4) (by positivity)
  obtain ⟨m,hm,hsmall⟩ := mark_probe S (show 0 < ε/4/K by positivity)
  obtain ⟨C,hC,hout⟩ := tailProbe_window hm
  have hf := tailProbe_unit m
  refine ⟨C,hC,tailProbe m,hf,hout,?_⟩
  have hcl := ((cellError_limit hfp).comp hn).eventually (gt_mem_nhds (half_pos he))
  filter_upwards [hsmall,hcl] with j hj hcl'
  have hv := step_meas S j (hb j)
  have hu := hf.comp (positive_meas.comp hv)
  have hsmall' := (mul_le_mul_of_nonneg_left hj hK.le).trans_eq (mul_div_cancel₀ _ hK.ne')
  have hrate := hui' j (fun w => tailProbe m (positive (stepAt S j (B j) w)))
    hu.measurable hu.bound
  rw [mark_base S j (hb j) hf] at hrate
  have hx := mark_bridge (W j) hfp (hN j) (Dyn j).integrable_d hv (step_pos S j (B j)) hf
  exact hx.trans ((add_le_add (hrate.trans (add_le_add le_rfl hsmall'))
    (le_of_lt hcl')).trans (by linarith))

theorem observed_right :
    ∃ (φ : ℕ → ℕ) (π : Kernel ST V), StrictMono φ ∧ IsMarkovKernel π ∧
      ∀ f : V → ℝ, Continuous f → (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
        WeakStar (refFlux R) (fun j => kernelTest (biasKernel (row (G (φ j)))) f)
          (kernelTest π f) :=
  (observed_tight Dyn S hb W hfp hN hn).extract

end LSV.GridKernel
