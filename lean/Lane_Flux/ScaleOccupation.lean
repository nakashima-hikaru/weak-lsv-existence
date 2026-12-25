module

public import Lane_Flux.ScaleInputs

@[expose] public section

/-!
# Theorem 1.1. Transport of occupation measures and of Borel row kernels

The time change acts on the first coordinate, not on the state. The
Jacobian factor in each map is identical for the joint and market laws.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal
namespace LSV.BernsteinGrid

variable {a T U : ℝ} {S : Basis} {d r : ℕ}

def scaleTimeEquiv (ha : 0 < a) : ℝ ≃ᵐ ℝ :=
  (Homeomorph.mulLeft₀ a ha.ne').toMeasurableEquiv

def scalePair {E : Type} [MeasurableSpace E] (ha : 0 < a) : ℝ × E ≃ᵐ ℝ × E :=
  (scaleTimeEquiv ha).prodCongr (MeasurableEquiv.refl E)

lemma scalePair_apply {E : Type} [MeasurableSpace E] (ha : 0 < a) (p : ℝ × E) :
    scalePair ha p = (a*p.1,p.2) := rfl

lemma scaleTime_prod (ha : 0 < a) (he : a*U = T) {E : Type} [MeasurableSpace E]
    (P : Measure E) [SFinite P] :
    ((dt U).prod P).map (scalePair ha) = ENNReal.ofReal a⁻¹ • (dt T).prod P := by
  change ((dt U).prod P).map (Prod.map (a*·) id) = _
  rw [← Measure.map_prod_map _ _ (measurable_const_mul _) measurable_id,
    Measure.map_id,scaleTime_dt ha he,Measure.prod_smul_left]

lemma scalePair_conj (ha : 0 < a) (he : a*U = T) {E : Type} [MeasurableSpace E]
    {F : Type} [MeasurableSpace F] (P : Measure E) [SFinite P] (f g : ℝ × E → F)
    (hf : Measurable f) (hg : Measurable g) (e : F ≃ᵐ F)
    (h : ∀ z, e (f z) = g (scalePair ha z)) :
    (((dt U).prod P).map f).map e =
      ENNReal.ofReal a⁻¹ • ((dt T).prod P).map g := by
  have heq : e ∘ f = g ∘ scalePair ha := funext h
  rw [Measure.map_map e.measurable hf,heq,
    ← Measure.map_map hg (scalePair ha).measurable,scaleTime_prod ha he,Measure.map_smul]
  exact hg.aemeasurable

lemma scaleOccupation {E : Type} [MeasurableSpace E] {X : Proc S E}
    (ha : 0 < a) (he : a*U = T) (hx : Measurable (fun z : ℝ × S.Ω ↦ X z.1 z.2)) :
    (occupation (scaleBasis S ha) U (scaleProc ha X)).map (scalePair ha) =
      ENNReal.ofReal a⁻¹ • occupation S T X :=
  scalePair_conj ha he S.P (fun z ↦ (z.1,X (a*z.1) z.2)) (fun z ↦ (z.1,X z.1 z.2))
    (measurable_fst.prodMk (hx.comp (scalePair ha).measurable))
    (measurable_fst.prodMk hx) (scalePair ha) (fun _ ↦ rfl)

lemma scaleJointOccupation {X : Proc S ℝ} {Y : Proc S (Vec d)}
    (ha : 0 < a) (he : a*U = T)
    (hx : Measurable (fun z : ℝ × S.Ω ↦ X z.1 z.2))
    (hy : Measurable (fun z : ℝ × S.Ω ↦ Y z.1 z.2)) :
    (jointOccupation (scaleBasis S ha) U (scaleProc ha X) (scaleProc ha Y)).map
      ((scalePair ha).prodCongr (MeasurableEquiv.refl (Vec d))) =
      ENNReal.ofReal a⁻¹ • jointOccupation S T X Y :=
  scalePair_conj ha he S.P
    (fun z ↦ ((z.1,X (a*z.1) z.2),Y (a*z.1) z.2))
    (fun z ↦ ((z.1,X z.1 z.2),Y z.1 z.2))
    ((measurable_fst.prodMk (hx.comp (scalePair ha).measurable)).prodMk
      (hy.comp (scalePair ha).measurable))
    ((measurable_fst.prodMk hx).prodMk hy)
    ((scalePair ha).prodCongr (MeasurableEquiv.refl (Vec d))) (fun _ ↦ rfl)

lemma scaleKernel_map {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) [SFinite μ] (R : Kernel E F) [IsMarkovKernel R] (e : E ≃ᵐ E) :
    (μ ⊗ₘ R.comap e e.measurable).map (e.prodCongr (MeasurableEquiv.refl F)) =
      (μ.map e) ⊗ₘ R := by
  ext A hA
  have hm := (e.prodCongr (MeasurableEquiv.refl F)).measurable
  rw [Measure.map_apply hm hA,Measure.compProd_apply (hm hA),
    Measure.compProd_apply hA,e.measurableEmbedding.lintegral_map]
  rfl

lemma finite_dt (T : ℝ) : IsFiniteMeasure (dt T) := by
  unfold dt
  infer_instance

lemma finite_marketOcc {D : Data d r} (M : Market D) :
    IsFiniteMeasure M.occupationMeasure := by
  let := finite_dt D.T
  unfold Market.occupationMeasure occupation
  infer_instance

end LSV.BernsteinGrid
