module

public import Lane_Flux.GridConv
public import Lane_Product.GridLimits

@[expose] public section

/-!
# From the spread reference measure to the unrestricted product tests.

The time measure is dt restricted to (0,T], the price measure is
Lebesgue measure restricted to [-1,2]. The singular part is carried
along by the same zero-extension, not interpreted as a function.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace LSV.ProductMeasure.Spread
open BernsteinGrid

variable {T : ℝ} {π Λ : Measure ST} {f : ST → ℝ} {fj : ℕ → ST → ℝ}
  {q : ℝ → ProbabilityMeasure ℝ}

def window (T : ℝ) : Set ST := Ioc 0 T ×ˢ Icc (-1) 2

theorem window_meas (T : ℝ) : MeasurableSet (window T) :=
  measurableSet_Ioc.prod measurableSet_Icc

theorem window_restrict (T : ℝ) :
    (volume : Measure ST).restrict (window T) = spreadRect T :=
  (Measure.prod_restrict _ _).symm

def ext (T : ℝ) (f : ST → ℝ) := (window T).indicator f

theorem ext_meas (T : ℝ) (hf : Measurable f) : Measurable (ext T f) :=
  hf.indicator (window_meas T)

theorem ext_nn (T : ℝ) (hf : ∀ x, 0 ≤ f x) (x : ST) : 0 ≤ ext T f x :=
  indicator_nonneg (fun _ _ => hf _) x

theorem ext_int (hf : Integrable f (spreadRect T)) : Integrable (ext T f) := by
  rw [ext,integrable_indicator_iff (window_meas T),IntegrableOn,window_restrict]
  exact hf

theorem ext_mul (T : ℝ) (f g : ST → ℝ) :
    (fun x => ext T f x * ext T g x) = ext T (fun x => f x * g x) :=
  (indicator_mul _ _ _).symm

theorem ext_min (T : ℝ) (f g : ST → ℝ) :
    (fun x => min (ext T f x) (ext T g x)) = ext T (fun x => min (f x) (g x)) := by
  funext x
  by_cases h : x ∈ window T <;> simp [ext,h]

theorem ext_weight (T : ℝ) (f : ST → ℝ) :
    weighted volume (ext T f) = weighted (spreadRect T) f := by
  have he : (fun x => ENNReal.ofReal (ext T f x)) =
      (window T).indicator (fun x => ENNReal.ofReal (f x)) := by
    funext x
    by_cases h : x ∈ window T <;> simp [ext,h]
  rw [weighted,he,withDensity_indicator (window_meas T),window_restrict]
  rfl

theorem ext_dist (T : ℝ) (f g : ST → ℝ) :
    (∫ x, |ext T f x-ext T g x|) = ∫ x, |f x-g x| ∂spreadRect T := by
  have he : (fun x => |ext T f x-ext T g x|) =
      (window T).indicator (fun x => |f x-g x|) := by
    funext x
    by_cases h : x ∈ window T <;> simp [ext,h]
  rw [he,integral_indicator (window_meas T),window_restrict]

theorem ext_sequence (h₀ : ∀ x, 0 ≤ f x) (hm : Measurable f)
    (hi : Integrable f (spreadRect T)) (hj : ∀ j, Integrable (fj j) (spreadRect T))
    (hlim : Tendsto (fun j => ∫ x, |fj j x-f x| ∂spreadRect T) atTop (𝓝 0))
    (hac : weighted (spreadRect T) f ≪ Λ) :
    FluxSequence volume Λ (fun j => ext T (fj j)) (ext T f) := by
  refine ⟨ext_nn T h₀,ext_meas T hm,ext_int hi,fun j => ext_int (hj j),?_,?_⟩
  · simp_rw [ext_dist]
    exact hlim
  · change weighted volume (ext T f) ≪ Λ
    rwa [ext_weight]

theorem occ_window (hq : Measurable q)
    (hs : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ x ∂occ T q hq, x ∈ window T := by
  apply Measure.ae_compProd_of_ae_ae (window_meas T)
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with t ht
  filter_upwards [hs t (Ioc_subset_Icc_self ht)] with u hu
  exact ⟨ht,⟨by linarith [hu.1],by linarith [hu.2]⟩⟩

theorem ext_singular (hs : ∀ᵐ x ∂π, x ∈ window T) :
    (volume : Measure ST) ⟂ₘ π.singularPart (spreadRect T) := by
  let ξ := π.singularPart (spreadRect T)
  obtain ⟨A,hA,hμ,hξ⟩ := (Measure.mutuallySingular_singularPart π (spreadRect T)).symm
  refine ⟨A ∩ window T,hA.inter (window_meas T),?_,?_⟩
  · rw [← window_restrict,Measure.restrict_apply hA] at hμ
    exact hμ
  · have hwin : ∀ᵐ x ∂ξ, x ∈ window T :=
      (ae_mono (Measure.singularPart_le _ _)) hs
    change ξ (A ∩ window T)ᶜ = 0
    rw [compl_inter]
    exact measure_union_null hξ (show ξ (window T)ᶜ = 0 from ae_iff.mp hwin)

theorem ext_steps (T : ℝ) {t : ℝ} (ht : t ∈ Ioc 0 T) {N : ℕ} (hN : 0 < N)
    (v : ℝ → ℕ → ℝ) (y : ℝ) :
    ext T (fun z => steps N (v z.1) z.2) (t,y) = steps N (v t) y := by
  by_cases hy : y ∈ Icc (-1:ℝ) 2
  · exact indicator_of_mem (show (t,y) ∈ window T from ⟨ht,hy⟩) _
  · have he : (t,y) ∉ window T := fun h => hy h.2
    rw [ext,indicator_of_notMem he,steps_zero _ (fun i hi h => hy (cell_subset hN hi h))]

end LSV.ProductMeasure.Spread
