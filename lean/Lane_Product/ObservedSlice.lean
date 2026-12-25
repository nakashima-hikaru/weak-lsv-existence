module

public import Lane_Product.MarkedSlice
public import Lane_RateUI.Observed

@[expose] public section

/-!
# §8. Observed finite blocks give the charged cell identities.

Both labels and rates use their a.e. equality on product space. The
underlying node/label law is needed only at deterministic times.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace LSV.ProductMeasure.Spread
open BernsteinGrid Coarse RateControl

variable {κ ι : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {N : ℕ} {R : RateControl.Reference} {G : Blocks R N κ ι}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {v d : Ω × ℝ → ℝ} (H : Observed G P v d)
  {z : ℝ × Ω → ℝ} {r p : ST → ℝ}

def atomSet (t : ℝ) (k : Node N) (i : ι) :=
  {w | H.node (w,t) = k ∧ H.label (w,t) = i}

omit [MeasurableSingletonClass κ] [IsProbabilityMeasure P] in
theorem atomSet_meas (t : ℝ) (k : Node N) (i : ι) :
    MeasurableSet (atomSet H t k i) := by
  exact (measurableSet_eq_fun (H.know.comp (measurable_id.prodMk measurable_const))
      (measurable_const (a := k))).inter
    (measurableSet_eq_fun (H.mark.comp (measurable_id.prodMk measurable_const))
      (measurable_const (a := i)))

def observedMass (z : ℝ × Ω → ℝ) (i : ι) (t : ℝ) (k : Node N) :=
  ∫ w in atomSet H t k i, z (t,w) ∂P

omit [MeasurableSingletonClass κ] in
theorem observed_slice (hz : UnitRow z) (t : ℝ) :
    MarkedSlice P (fun w => H.node (w,t)) (fun w => H.label (w,t))
      (fun w => z (t,w)) (observedMass H z) t :=
  ⟨atomSet_meas H t,(hz.comp (measurable_const.prodMk measurable_id)).integrable,
    fun _ _ => rfl⟩

omit [MeasurableSingletonClass κ] in
theorem observed_bounds (hz : UnitRow z) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (k : Node N) (i : ι) :
    observedMass H z i t k ∈ Icc (0:ℝ) ((G.block t).n t k i) := by
  constructor
  · exact integral_nonneg fun w => (hz.bound (t,w)).1
  · rw [← H.atom _ ht k i]
    change _ ≤ P.real (atomSet H t k i)
    rw [← setIntegral_one_eq_measureReal]
    exact integral_mono ((observed_slice H hz t).integrable.integrableOn)
      (integrable_const (1:ℝ)) (fun w => (hz.bound (t,w)).2)

def SliceRows (z : ℝ × Ω → ℝ) (r p : ST → ℝ) :=
  ∀ᵐ t ∂dt₁, ∀ k : Node N, ∀ y ∈ cell N k.val,
    r (t,y) = ordinary (G.block t) (observedMass H z) t k ∧
    p (t,y) = biased (G.block t) (observedMass H z) t k

omit [MeasurableSingletonClass κ] in
theorem charged_of_observed (hz : UnitRow z) (h : SliceRows H z r p) :
    Charged P 1 R.L (H.node ∘ Prod.swap) (H.A ∘ Prod.swap) z r ∧
    Charged P 1 R.L (H.node ∘ Prod.swap) (d ∘ Prod.swap) z p := by
  have he : ∀ᵐ t ∂volume, ∀ j : κ, t ∈ Icc (G.segment j).s (G.segment j).b →
      ∀ k i, (G.segment j).speed k i t = (G.segment j).raw t k i := by
    rw [ae_all_iff]
    exact fun j => (ae_restrict_iff' measurableSet_Icc).mp (G.segment j).simultaneous
  apply eventually_and.mp
  filter_upwards [h,slices H.speed,ae_restrict_of_ae he,ae_restrict_mem measurableSet_Ioc]
    with t hs hd ht ha
  have hb := G.covers t (Ioc_subset_Icc_self ha)
  have hf : (G.block t).L = R.L := G.flux _
  have hq : (G.block t).q = R.q := G.price _
  rw [← hf]
  constructor
  · refine (observed_slice H hz t).reference hb ?_ (fun k y hy => (hs k y hy).1)
    apply Eventually.of_forall
    intro w
    simp only [Function.comp_apply,Observed.A,Prod.swap_prod_mk,baseline,hf,hq]
  · refine (observed_slice H hz t).actual hb ?_ (fun k y hy => (hs k y hy).2)
    filter_upwards [hd] with w hw
    exact hw.trans (ht (G.pick t) hb _ _)

end LSV.ProductMeasure.Spread
