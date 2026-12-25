/-
Theorem 4.1. Once the conditional distribution on a compact state
is a point, pull scalar square tests back to the original finite
measure space. A finite net avoids any separability condition there.
Uses the auxiliary stable metric and compact rigidity results.
-/
module

public import Lane_Rigidity.PairRows
public import Lane_Rigidity.CompactRigidity

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Metric TopologicalSpace
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Young
section Metric
variable {X Y T : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MetricSpace T] [MeasurableSpace T] [BorelSpace T] [CompactSpace T]
  [SecondCountableTopology T] {μ : Measure X} [IsFiniteMeasure μ]
  {B : X → Y} {Z : ℕ → X → T} {K : Kernel Y T} [IsMarkovKernel K]

theorem Across.square (h : Across μ B Z K) (hB : Measurable B)
    (hZ : ∀ n, Measurable (Z n)) {z : Y → T} (hz : Measurable z)
    (he : ∀ᵐ x ∂μ, K (B x) = Measure.dirac (z (B x)))
    {F : T → ℝ} (hF : Continuous F) :
    Tendsto (fun n => ∫ x, (F (Z n x)-F (z (B x)))^2 ∂μ) atTop (𝓝 0) := by
  have hu : Continuous (fun y => F y ^ 2) := hF.pow 2
  have h₁ := h.test hu (fun _ => 1) (integrable_const _)
  simp only [one_mul] at h₁
  have h₂ := h.test hF _ (continuous_comp_int (μ.map B) hF hz)
  let D := ∫ x, F (z (B x))^2 ∂μ
  have eq₁ : (∫ y, ∫ t, F t ^ 2 ∂K y ∂μ.map B) = D := by
    rw [integral_map hB.aemeasurable (continuous_mean_int K (μ.map B) hu).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx,integral_dirac' _ _ hu.stronglyMeasurable]
  have eq₂ : (∫ y, F (z y) * (∫ t, F t ∂K y) ∂μ.map B) = D := by
    have hm : AEStronglyMeasurable (fun y => F (z y) * (∫ t, F t ∂K y)) (μ.map B) :=
      ((hF.measurable.comp hz).mul
        (hF.measurable.stronglyMeasurable.integral_kernel (κ := K)).measurable).aestronglyMeasurable
    rw [integral_map hB.aemeasurable hm]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx,integral_dirac' _ _ hF.stronglyMeasurable,sq]
  rw [eq₁] at h₁
  rw [eq₂] at h₂
  have h₃ := (h₁.sub (h₂.const_mul 2)).add_const D
  rw [show D - 2*D + D = 0 by ring] at h₃
  apply h₃.congr'
  refine Eventually.of_forall fun n => ?_
  have hi := continuous_comp_int μ hu (hZ n)
  have hj := continuous_comp_int μ hu (hz.comp hB)
  have hk := continuous_comp_int μ (F := fun p : T × T => F p.1 * F p.2)
    ((hF.comp continuous_fst).mul (hF.comp continuous_snd)) ((hz.comp hB).prodMk (hZ n))
  change (∫ x, F (Z n x)^2 ∂μ) - 2*(∫ x, F (z (B x))*F (Z n x) ∂μ) + D = _
  unfold D
  erw [← integral_const_mul, ← integral_sub hi (hk.const_mul 2),
    ← integral_add (hi.sub (hk.const_mul 2)) hj]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => by simp only [Pi.sub_apply, Function.comp_apply]; ring

theorem Across.metric (h : Across μ B Z K) (hB : Measurable B)
    (hZ : ∀ n, Measurable (Z n)) {z₀ : Y → T} (hz₀ : Measurable z₀)
    (he : ∀ᵐ x ∂μ, K (B x) = Measure.dirac (z₀ (B x))) :
    TendstoInMeasure μ Z atTop (z₀ ∘ B) := by
  let z := z₀ ∘ B
  have hz : Measurable z := hz₀.comp hB

  classical
  apply tendstoInMeasure_iff_measureReal_dist.mpr
  intro ε hε
  obtain ⟨s,_,hs,hcover⟩ := finite_cover_balls_of_compact (X := T) isCompact_univ
    (by positivity : 0 < ε/4)
  let t := hs.toFinset
  let c := (ε/2)^2
  have hc : 0 < c := by unfold c; positivity
  let E := fun n => {x | ε ≤ dist (Z n x) (z x)}
  have hE (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_le measurable_const ((hZ n).dist hz)
  let U := fun n y x => (dist (Z n x) y - dist (z x) y)^2
  have hi (n : ℕ) (y : T) : Integrable (U n y) μ :=
    continuous_comp_int μ (F := fun p : T × T => (dist p.1 y-dist p.2 y)^2)
      (by fun_prop) ((hZ n).prodMk hz)
  have hnet (n : ℕ) (x : X) :
      (E n).indicator (fun _ => c) x ≤ ∑ y ∈ t, U n y x := by
    by_cases hx : x ∈ E n
    · rw [indicator_of_mem hx]
      obtain ⟨y,hy,hball⟩ := mem_iUnion₂.mp (hcover (mem_univ (z x)))
      have hy' : y ∈ t := hs.mem_toFinset.mpr hy
      apply le_trans _ (Finset.single_le_sum (f := fun y => U n y x)
        (fun _ _ => sq_nonneg _) hy')
      change ε ≤ dist (Z n x) (z x) at hx
      have hd := mem_ball.mp hball
      have ht := dist_triangle (Z n x) y (z x)
      rw [dist_comm y (z x)] at ht
      exact pow_le_pow_left₀ (half_pos hε).le (by linarith :
        ε/2 ≤ dist (Z n x) y - dist (z x) y) 2
    · rw [indicator_of_notMem hx]
      exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hbound (n : ℕ) : μ.real (E n) ≤ (∑ y ∈ t, ∫ x, U n y x ∂μ) / c := by
    have hi' := integral_mono ((integrable_const c).indicator (hE n))
      (integrable_finsetSum t (fun y _ => hi n y)) (hnet n)
    rw [integral_indicator_const _ (hE n),smul_eq_mul,integral_finsetSum t
      (fun y _ => hi n y)] at hi'
    exact (le_div_iff₀ hc).mpr hi'
  have hsum : Tendsto (fun n => ∑ y ∈ t, ∫ x, U n y x ∂μ) atTop (𝓝 (∑ _ ∈ t, (0:ℝ))) := by
    apply tendsto_finsetSum
    intro y _
    exact h.square hB hZ hz₀ he (F := fun z => dist z y) (continuous_id.dist continuous_const)
  rw [Finset.sum_const_zero] at hsum
  have hdiv := hsum.div_const c
  rw [zero_div] at hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
    (fun _ => measureReal_nonneg) hbound


end Metric

open Rigidity
variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  [CompactSpace A] [PolishSpace A]
  {X : Type*} [MeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]
  {Z : ℕ → X → Triple A} {r q : X → ProbabilityMeasure A} {a : C(A,ℝ)}

local instance : BorelSpace (ProbabilityMeasure A) := law_borel
local instance : PolishSpace (ProbabilityMeasure A) := law_polish

/-- Every subsequence has a further subsequence with an a.e. limit
equal to the prescribed centre. The same proof recovers the
previously unknown finiteness and exact bias of the limiting row. -/
theorem OneSided.compact_rigidity [Nonempty A]
    (h : OneSided μ Z r q a) (hr : Measurable r) (hq : Measurable q)
    (hZ : ∀ n, Measurable (Z n)) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1)
    (hr' : ∀ᵐ x ∂μ, ∀ᵐ y ∂(r x : Measure A), 0 < a y ∧ a y < 1)
    (hq' : ∀ᵐ x ∂μ, ∀ᵐ y ∂(q x : Measure A), 0 < a y ∧ a y < 1) :
    (∀ᵐ x ∂μ, ValidRow a (r x) (q x)) ∧
      ∀ s : ℕ → ℕ, StrictMono s → ∃ t : ℕ → ℕ, StrictMono t ∧
        ∀ᵐ x ∂μ, Tendsto (fun j => Z (s (t j)) x) atTop (𝓝 (centre a (r x) (q x))) := by
  classical
  let p₀ : ProbabilityMeasure A := ⟨Measure.dirac (Classical.arbitrary A),by infer_instance⟩
  have : Nonempty (Triple A) := ⟨(p₀,p₀,clipLevel 1)⟩
  let : MetricSpace (Triple A) := metrizableSpaceMetric _
  have hlim (s : ℕ → ℕ) (hs : StrictMono s) :
      (∀ᵐ x ∂μ, ValidRow a (r x) (q x)) ∧
      ∃ t : ℕ → ℕ, StrictMono t ∧
        ∀ᵐ x ∂μ, Tendsto (fun j => Z (s (t j)) x) atTop (𝓝 (centre a (r x) (q x))) := by
    obtain ⟨t,K,ht,hK,hs'⟩ := extract_pair μ (hr.prodMk hq) (Z ∘ s) (fun i => hZ (s i))
    have : IsMarkovKernel K := hK
    have hrow := ae_of_ae_map (hr.prodMk hq).aemeasurable
      (((h.comp hs).comp ht).pair_rows hr hq hs')
    have hc : ∀ᵐ x ∂μ, ValidRow a (r x) (q x) ∧
        K (r x,q x) = Measure.dirac (centre a (r x) (q x)) := by
      filter_upwards [hrow,hr',hq'] with x hx hx' hx''
      exact hx.dirac ha hx' hx''
    have hd := hc.mono (fun _ hx => hx.2)
    obtain ⟨u,hu,h₀⟩ := (hs'.metric (hr.prodMk hq) (fun i => hZ (s (t i)))
      (centre_measurable a measurable_fst measurable_snd) hd).exists_seq_tendsto_ae
    exact ⟨hc.mono (fun _ hx => hx.1),t ∘ u,ht.comp hu,h₀⟩
  exact ⟨(hlim id strictMono_id).1,fun s hs => (hlim s hs).2⟩

end LSV.Young
