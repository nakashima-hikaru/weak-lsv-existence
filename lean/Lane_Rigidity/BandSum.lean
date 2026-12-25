/-
Section 4. Geometric partition on the raw positive coordinate. All estimates
are squared L² inequalities, first on finite unions, then on arbitrary
measurable sets by monotone exhaustion and dominated convergence.
-/
module

public import Lane_Rigidity.BandWeights

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Band
open Rigidity
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P Q : Kernel Ω α} [IsMarkovKernel P] [IsMarkovKernel Q]
  {M : Ω → ℝ} {v w : α → ℝ} {s t : Set α} {k : ℝ}

theorem Setting.union (h : Setting μ P Q v M) (hk : 0 ≤ k)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : Disjoint s t)
    (hs' : Bound μ P Q v k s) (ht' : Bound μ P Q v k t) :
    Bound μ P Q v k (s ∪ t) := by
  unfold Bound
  rw [h.left.cells_union P ht hst,h.right.cells_union Q ht hst,
    h.left.mass_union (P ∘ₘ μ) ht hst,h.right.mass_union (Q ∘ₘ μ) ht hst]
  apply box_merge (M := M) (h.left.cells P hs) (h.right.cells Q hs)
    (h.left.cells P ht) (h.right.cells Q ht) _ hk
    (h.left.mass_bounds _ hs).1 (h.right.mass_bounds _ hs).1
    (h.left.mass_bounds _ ht).1 (h.right.mass_bounds _ ht).1 hs' ht'
  filter_upwards [h.relation hs,h.relation ht] with o ho ho'
  exact ⟨ho.1,ho.2,ho'.2⟩

theorem Setting.finUnion (h : Setting μ P Q v M) (hk : 0 ≤ k)
    (D : ℤ → Set α) (hm : ∀ j, MeasurableSet (D j))
    (hd : Pairwise (Function.onFun Disjoint D)) (hb : ∀ j, Bound μ P Q v k (D j))
    (J : Finset ℤ) : Bound μ P Q v k (⋃ j ∈ J, D j) := by
  induction J using Finset.induction_on with
  | empty => simp [Bound,box,cells,mass]
  | @insert i J hi ih =>
    rw [Finset.set_biUnion_insert]
    apply h.union hk (hm i) (J.measurableSet_biUnion fun j _ => hm j) _ (hb i) ih
    exact disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj =>
      hd (show i ≠ j from fun he => hi (he ▸ hj))

theorem UnitFn.mass_tendsto {ι : Type*} [Preorder ι] [(atTop : Filter ι).IsCountablyGenerated]
    (hw : UnitFn w) (p : Measure α) [IsProbabilityMeasure p]
    {D : ι → Set α} (hm : ∀ j, MeasurableSet (D j)) (hd : Monotone D)
    (hcov : ⋃ j, D j = s) :
    Tendsto (fun j => mass w p (D j)) atTop (𝓝 (mass w p s)) := by
  rw [← hcov]
  exact tendsto_setIntegral_of_monotone hm hd (hw.integrable p).integrableOn

theorem Setting.increasing (h : Setting μ P Q v M)
    {D : Finset ℤ → Set α} (hm : ∀ j, MeasurableSet (D j)) (hd : Monotone D)
    (hcov : ⋃ j, D j = s) (hb : ∀ j, Bound μ P Q v k (D j)) :
    Bound μ P Q v k s := by
  have ht : Tendsto (fun j => box μ (cells (L v) P (D j)) (cells (R v) Q (D j)))
      atTop (𝓝 (box μ (cells (L v) P s) (cells (R v) Q s))) := by
    unfold box
    have hu j := (h.left.cells P (hm j)).mul (h.right.cells Q (hm j))
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    · exact Eventually.of_forall fun j => (hu j).meas.aestronglyMeasurable
    · exact Eventually.of_forall fun j => Eventually.of_forall fun o => by
        rw [Real.norm_eq_abs]
        exact unit_abs ((hu j).bounds o)
    · exact integrable_const _
    · exact Eventually.of_forall fun o =>
        (h.left.mass_tendsto (P o) hm hd hcov).mul (h.right.mass_tendsto (Q o) hm hd hcov)
  exact le_of_tendsto_of_tendsto ht
    ((tendsto_const_nhds.mul (h.left.mass_tendsto (P ∘ₘ μ) hm hd hcov)).mul
      (h.right.mass_tendsto (Q ∘ₘ μ) hm hd hcov))
    (Eventually.of_forall fun j => hb j)

theorem Setting.geometric (h : Setting μ P Q v M) (hs : MeasurableSet s) (hk : 1 < k) :
    Bound μ P Q v k s := by
  let D := fun j : ℤ => s ∩ v ⁻¹' Ico (k ^ j) (k ^ (j+1))
  have hm (j : ℤ) : MeasurableSet (D j) := hs.inter (h.meas measurableSet_Ico)
  have h0 : 0 < k := zero_lt_one.trans hk
  have hd : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    rcases hij.lt_or_gt with h₁|h₂
    · exact (not_lt.mpr ((zpow_le_zpow_right₀ hk.le (Int.add_one_le_of_lt h₁)).trans hj.2.1))
        hi.2.2
    · exact (not_lt.mpr ((zpow_le_zpow_right₀ hk.le (Int.add_one_le_of_lt h₂)).trans hi.2.1))
        hj.2.2
  have hb (j : ℤ) : Bound μ P Q v k (D j) := by
    apply h.band (hm j) (zpow_pos h0 j)
    intro x hx
    refine ⟨hx.2.1,?_⟩
    rw [mul_comm k,← zpow_add_one₀ h0.ne']
    exact hx.2.2.le
  let U := fun J : Finset ℤ => ⋃ j ∈ J, D j
  have hm' (J : Finset ℤ) : MeasurableSet (U J) :=
    J.measurableSet_biUnion fun j _ => hm j
  have hd' : Monotone U := by
    intro I J hij
    exact biUnion_subset_biUnion_left hij
  have he : ⋃ j, U j = s := by
    ext x
    simp only [U,D,mem_iUnion,mem_inter_iff,mem_preimage]
    constructor
    · rintro ⟨_,_,_,hx,_⟩
      exact hx
    · intro hx
      obtain ⟨j,hj⟩ := exists_mem_Ico_zpow (h.pos x) hk
      exact ⟨{j},j,Finset.mem_singleton_self j,hx,hj⟩
  exact h.increasing hm' hd' he (h.finUnion h0.le D hm hd hb)

/-- (Cupper). No endpoint or zero-band correction appears. -/
theorem Setting.upper (h : Setting μ P Q v M) (hs : MeasurableSet s) :
    box μ (cells (L v) P s) (cells (R v) Q s) ≤
      mass (L v) (P ∘ₘ μ) s * mass (R v) (Q ∘ₘ μ) s := by
  have hu : Tendsto (fun k : ℝ => k * mass (L v) (P ∘ₘ μ) s * mass (R v) (Q ∘ₘ μ) s)
      (𝓝[>] (1:ℝ)) (𝓝 (1 * mass (L v) (P ∘ₘ μ) s * mass (R v) (Q ∘ₘ μ) s)) :=
    (show Tendsto (fun k : ℝ => k) (𝓝[>] (1:ℝ)) (𝓝 1) from nhdsWithin_le_nhds).mul_const _
      |>.mul_const _
  rw [one_mul] at hu
  exact ge_of_tendsto hu (eventually_mem_nhdsWithin.mono fun _ hk => h.geometric hs hk)

end LSV.Band
