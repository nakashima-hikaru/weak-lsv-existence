module

public import LSV.GridContinuousLimit
public import LSV.SegmentImmersion

@[expose] public section

/-! §7 raw histories.  Use the continuous stopped extension of Z to the
whole interval.  A joint generating set uses finitely many prices and the
stopped base path, and is closed in these observation coordinates. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.Glue
open scoped BoundedContinuousFunction
namespace Past

structure Stops (Z : Type*) [MetricSpace Z] where
  cut : I → Z → Z
  continuous : Continuous (Function.uncurry cut)
  nest : ∀ {s t}, s ≤ t → ∀ z, cut s (cut t z) = cut s z
  finish : ∀ z, cut 1 z = z

def canonical (E : Type*) [MetricSpace E] : Stops C(I,E) where
  cut t z := ⟨fun r => z (min r t),z.continuous.comp (continuous_id.min continuous_const)⟩
  continuous := by
    let F : C((I × C(I,E)) × I,E) :=
      ⟨fun p => p.1.2 (min p.2 p.1.1),
        continuous_fst.snd.eval (continuous_snd.min continuous_fst.fst)⟩
    exact F.curry.continuous
  nest := by
    intro s t h z
    ext r
    change z (min (min r s) t) = z (min r s)
    rw [min_eq_left ((min_le_right _ _).trans h)]
  finish := by
    intro z
    ext r
    change z (min r 1) = z r
    rw [min_eq_left (show r ≤ 1 from le_top)]


variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] (H : Stops Z)

namespace Stops

omit [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
lemma cut_cont (t : I) : Continuous (H.cut t) :=
  H.continuous.comp (continuous_const.prodMk continuous_id)

omit [SecondCountableTopology Z] in
lemma cut_meas (t : I) : Measurable (H.cut t) := (H.cut_cont t).measurable

abbrev joint (Z : Type*) := SkorokhodD01 × Z

def obs {ι : Type*} (r : ι → I) (t : I) (w : joint Z) : (ι → ℝ) × Z :=
  (fun i => w.1 (min (r i) t),H.cut t w.2)

omit [SecondCountableTopology Z] in
lemma obs_meas {ι : Type*} [Fintype ι] (r : ι → I) (t : I) : Measurable (H.obs r t) :=
  (Measurable.of_eval (fun i =>
    (SkorokhodD01.measurable_eval (min (r i) t)).comp measurable_fst)).prodMk
      ((H.cut_meas t).comp measurable_snd)

def cylinders (t : I) : Set (Set (joint Z)) :=
  {A | ∃ (ι : Type) (_ : Fintype ι) (r : ι → I) (D : Set ((ι → ℝ) × Z)),
     IsClosed D ∧ H.obs r t ⁻¹' D = A}

omit [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
lemma piCyl (t : I) : IsPiSystem (H.cylinders t) := by
  rintro _ ⟨ι,hι,r,D,hD,rfl⟩ _ ⟨κ,hκ,s,E,hE,rfl⟩ _
  let L : ((ι ⊕ κ → ℝ) × Z) → (ι → ℝ) × Z := fun d => (fun i => d.1 (.inl i),d.2)
  let R : ((ι ⊕ κ → ℝ) × Z) → (κ → ℝ) × Z := fun d => (fun i => d.1 (.inr i),d.2)
  have hl : Continuous L :=
    (continuous_pi (fun i => (continuous_apply (Sum.inl i)).comp continuous_fst)).prodMk continuous_snd
  have hr : Continuous R :=
    (continuous_pi (fun i => (continuous_apply (Sum.inr i)).comp continuous_fst)).prodMk continuous_snd
  exact ⟨ι ⊕ κ,inferInstance,Sum.elim r s,L ⁻¹' D ∩ R ⁻¹' E,
    (hD.preimage hl).inter (hE.preimage hr),rfl⟩

def raw : Filtration I (inferInstance : MeasurableSpace Z) where
  seq t := MeasurableSpace.comap (H.cut t) inferInstance
  mono' := by
    intro s t h
    rintro _ ⟨A,hA,rfl⟩
    refine ⟨H.cut s ⁻¹' A,H.cut_meas _ hA,?_⟩
    rw [← Set.preimage_comp,show H.cut s ∘ H.cut t = H.cut s from funext (H.nest h)]
  le' t := measurable_iff_comap_le.mp (H.cut_meas t)

def lifted : Filtration I (inferInstance : MeasurableSpace (joint Z)) where
  seq t := (H.raw t).comap Prod.snd
  mono' := by
    intro s t h
    rintro _ ⟨A,hA,rfl⟩
    exact ⟨A,H.raw.mono h _ hA,rfl⟩
  le' t := measurable_iff_comap_le.mp (measurable_snd.mono le_rfl (H.raw.le t))

def combined : Filtration I (inferInstance : MeasurableSpace (joint Z)) where
  seq t := MeasurableSpace.generateFrom (H.cylinders t)
  mono' := by
    intro s t h
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨ι,hι,r,D,hD,rfl⟩
    apply MeasurableSpace.measurableSet_generateFrom
    let f : ((ι → ℝ) × Z) → (ι → ℝ) × Z := fun p => (p.1,H.cut s p.2)
    have hf : Continuous f := continuous_fst.prodMk ((H.cut_cont s).comp continuous_snd)
    refine ⟨ι,hι,(fun i => min (r i) s),f ⁻¹' D,hD.preimage hf,?_⟩
    rw [← Set.preimage_comp]
    congr 1
    funext w
    apply Prod.ext
    · funext i
      change w.1 (min (min (r i) s) t) = w.1 (min (r i) s)
      rw [min_eq_left ((min_le_right _ _).trans h)]
    · exact H.nest h _
  le' t := by
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨ι,hι,r,D,hD,rfl⟩
    exact H.obs_meas r t hD.measurableSet

lemma obs_raw {ι : Type} [Fintype ι] (r : ι → I) (t : I) :
    Measurable[H.combined t] (H.obs r t) := by
  refine @measurable_of_isClosed _ _ _ _ _ (H.combined t) _ ?_
  intro D hD
  exact MeasurableSpace.measurableSet_generateFrom (s:=H.cylinders t)
    ⟨ι,inferInstance,r,D,hD,rfl⟩

lemma lifted_le : H.lifted ≤ H.combined := by
  intro t
  rintro _ ⟨_,⟨A,hA,rfl⟩,rfl⟩
  exact (measurable_snd.comp (H.obs_raw (fun _ : Unit => t) t)) hA

lemma eval_combined {s t : I} (h : s ≤ t) :
    Measurable[H.combined t] (fun w : joint Z => w.1 s) := by
  have hm := (measurable_pi_apply ()).comp (measurable_fst.comp
    (H.obs_raw (fun _ : Unit => s) t))
  simpa only [Function.comp_def,obs,min_eq_left h] using hm

lemma minimal (t : I) {m : MeasurableSpace (joint Z)} (h : H.lifted t ≤ m)
    (he : ∀ s ≤ t, Measurable[m] (fun w : joint Z => w.1 s)) :
    H.combined t ≤ m := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨ι,hι,r,D,hD,rfl⟩
  have hc : Measurable[m] (fun w : joint Z => H.cut t w.2) :=
    fun _ hA => h _ ⟨_,⟨_,hA,rfl⟩,rfl⟩
  exact ((Measurable.of_eval (fun i => he _ (min_le_right (r i) t))).prodMk hc)
     hD.measurableSet

end Stops
end Past
end LSV.RateControl
