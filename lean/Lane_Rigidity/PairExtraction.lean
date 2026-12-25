/-
Section 4. Joint compactification on the two prescribed probability laws.
No countable generation, topology or standard Borel hypothesis on X.
The Y variable is the pair of limiting rows, T the approximating pair
together with its (bounded) normalization coordinate. Only laws on Y × T
are disintegrated. Prokhorov and test-density steps adapted from the
verified auxiliary Young-kernel compactness module.
-/
module

public import Lane_Rigidity.StableTests

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal ProbabilityTheory Topology BoundedContinuousFunction

namespace LSV.Young
variable {X Y T : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace T] [MeasurableSpace T]

/-- Stable testing only against functions of the conditioning map B. -/
def Across (μ : Measure X) (B : X → Y) (Z : ℕ → X → T) (K : Kernel Y T) : Prop :=
  ∀ g : Y → ℝ, Integrable g (μ.map B) → ∀ F : T →ᵇ ℝ,
    Tendsto (fun j => ∫ x, g (B x) * F (Z j x) ∂μ) atTop
      (𝓝 (∫ y, g y * (∫ z, F z ∂K y) ∂μ.map B))

section Dense
variable {μ : Measure X} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem across_error {f g u : X → ℝ} {b : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hu : Measurable u)
    (hb : ∀ x, ‖u x‖ ≤ b) :
    |(∫ x, f x * u x ∂μ) - (∫ x, g x * u x ∂μ)| ≤
      (∫ x, ‖f x - g x‖ ∂μ) * b := by
  have hu' : ∀ᵐ x ∂μ, ‖u x‖ ≤ b := Eventually.of_forall hb
  have hi := hf.mul_bdd hu.aestronglyMeasurable hu'
  have hj := hg.mul_bdd hu.aestronglyMeasurable hu'
  rw [← integral_sub hi hj, ← Real.norm_eq_abs, ← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (hi.sub hj).norm ((hf.sub hg).norm.mul_const b)
  intro x
  change ‖f x * u x - g x * u x‖ ≤ ‖f x - g x‖ * b
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)

theorem across_dense [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y]
    {B : X → Y} (hB : Measurable B)
    (f : ℕ → X → ℝ) (u : Y → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hfm : ∀ n, Measurable (f n)) (hum : Measurable u)
    (hfb : ∀ n x, ‖f n x‖ ≤ b) (hub : ∀ y, ‖u y‖ ≤ b)
    (h : ∀ g : Y →ᵇ ℝ, Tendsto (fun j => ∫ x, g (B x) * f j x ∂μ) atTop
      (𝓝 (∫ y, g y * u y ∂μ.map B))) (g : Y → ℝ) (hg : Integrable g (μ.map B)) :
    Tendsto (fun j => ∫ x, g (B x) * f j x ∂μ) atTop (𝓝 (∫ y, g y * u y ∂μ.map B)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hb' : 0 < 4*(b+1) := by linarith
  obtain ⟨v,hv,hvi⟩ := hg.exists_boundedContinuous_integral_sub_le (div_pos hε hb')
  have hd : (∫ y, ‖g y-v y‖ ∂μ.map B) * b ≤ ε/4 := by
    have hle := (le_div_iff₀ hb').mp hv
    have hn : 0 ≤ ∫ y, ‖g y-v y‖ ∂μ.map B := integral_nonneg (fun _ => norm_nonneg _)
    linarith
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((across_error hg hvi hum hub).trans hd)
  have hd' : (∫ x, ‖g (B x)-v (B x)‖ ∂μ) * b ≤ ε/4 := by
    have hm : AEStronglyMeasurable (fun y => ‖g y-v y‖) (μ.map B) :=
      (hg.sub hvi).norm.aestronglyMeasurable
    rw [integral_map hB.aemeasurable hm] at hd
    exact hd
  filter_upwards [(Metric.tendsto_nhds.mp (h v)) (ε/2) (half_pos hε)] with j hj
  obtain ⟨h₃,h₄⟩ := abs_le.mp ((across_error (hg.comp_measurable hB)
    (hvi.comp_measurable hB) (hfm j) (hfb j)).trans hd')
  simp only [Function.comp_apply] at h₃ h₄
  rw [Real.dist_eq,abs_lt] at hj ⊢
  constructor <;> linarith
end Dense

section PairGraph
variable [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y]
  [PolishSpace T] [BorelSpace T] [CompactSpace T] [Nonempty T]
  (μ : Measure X) [IsProbabilityMeasure μ] {B : X → Y} (hB : Measurable B)
  (Z : ℕ → X → T) (hZ : ∀ n, Measurable (Z n))

def pairGraph (μ : Measure X) [IsProbabilityMeasure μ] (B : X → Y) (Z : X → T) :
    ProbabilityMeasure (Y × T) :=
  ⟨μ.map (fun x => (B x,Z x)),inferInstance⟩

include hB hZ in
omit [TopologicalSpace T] [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y] [PolishSpace T] [BorelSpace T] [CompactSpace T] [Nonempty T] in
theorem pairGraph_fst (n : ℕ) :
    (pairGraph μ B (Z n) : Measure (Y × T)).fst = μ.map B := by
  change (μ.map (fun x => (B x,Z n x))).map Prod.fst = μ.map B
  erw [Measure.map_map measurable_fst (hB.prodMk (hZ n))]
  rfl

include hB hZ in
omit [Nonempty T] in
theorem pairGraph_limit :
    ∃ (ν : ProbabilityMeasure (Y × T)) (s : ℕ → ℕ), StrictMono s ∧
      Tendsto (fun n => pairGraph μ B (Z (s n))) atTop (𝓝 ν) ∧
      (ν : Measure (Y × T)).fst = μ.map B := by
  let G := fun n => pairGraph μ B (Z n)
  let A := range G
  have ht : IsTightMeasureSet {((p : ProbabilityMeasure (Y × T)) : Measure (Y × T)) | p ∈ A} := by
    apply IsTightMeasureSet.prodMk
    · apply (isTightMeasureSet_singleton (μ := μ.map B)).subset
      rintro _ ⟨_,⟨_,⟨n,rfl⟩,rfl⟩,rfl⟩
      exact pairGraph_fst μ hB Z hZ n
    · exact IsTightMeasureSet.of_compactSpace
  have hcomp := isCompact_closure_of_isTightMeasureSet (S := A) ht
  obtain ⟨ν,_,s,hs,hlim⟩ := hcomp.tendsto_subseq
    (x := G) (fun n => subset_closure (mem_range_self n))
  refine ⟨ν,s,hs,hlim,?_⟩
  have hfst := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_fst
  let u : ProbabilityMeasure Y := ⟨μ.map B,inferInstance⟩
  have hconst : Tendsto (fun n => (G (s n)).map Prod.fst) atTop (𝓝 u) := by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n => Subtype.ext (pairGraph_fst μ hB Z hZ (s n)).symm
  have he : ν.map Prod.fst = u := tendsto_nhds_unique hfst hconst
  exact congrArg (fun p : ProbabilityMeasure Y => p.toMeasure) he

include hB hZ in
omit [CompactSpace T] in
theorem pairGraph_stable {ν : ProbabilityMeasure (Y × T)}
    (hlim : Tendsto (fun n => pairGraph μ B (Z n)) atTop (𝓝 ν))
    (he : (ν : Measure (Y × T)).fst = μ.map B) :
    Across μ B Z (ν : Measure (Y × T)).condKernel := by
  let K := (ν : Measure (Y × T)).condKernel
  have hd : μ.map B ⊗ₘ K = (ν : Measure (Y × T)) := by
    rw [← he]
    exact Measure.disintegrate _ _
  intro g hg F
  let u := fun x => ∫ y, F y ∂K x
  have hum : Measurable u := (F.continuous.measurable.stronglyMeasurable.integral_kernel
    (κ := K)).measurable
  have hub (x : Y) : ‖u x‖ ≤ ‖F‖ := by
    simpa only [probReal_univ,mul_one] using (norm_integral_le_of_norm_le_const
      (μ := K x) (Eventually.of_forall F.norm_coe_le_norm))
  apply across_dense hB (fun n x => F (Z n x)) u (norm_nonneg F)
    (fun n => F.continuous.measurable.comp (hZ n)) hum
    (fun _ _ => F.norm_coe_le_norm _) hub _ g hg
  intro v
  let w : Y × T →ᵇ ℝ :=
    (v.compContinuous ⟨Prod.fst,continuous_fst⟩) * (F.compContinuous ⟨Prod.snd,continuous_snd⟩)
  have hi : Integrable w (μ.map B ⊗ₘ K) :=
    Integrable.of_bound w.continuous.measurable.aestronglyMeasurable ‖w‖
      (Eventually.of_forall w.norm_coe_le_norm)
  have eqn (n : ℕ) : (∫ p, w p ∂(pairGraph μ B (Z n) : Measure (Y × T))) =
      ∫ x, v (B x) * F (Z n x) ∂μ := by
    exact integral_map (hB.prodMk (hZ n)).aemeasurable
      w.continuous.measurable.aestronglyMeasurable
  have eqv : (∫ p, w p ∂(ν : Measure (Y × T))) = ∫ y, v y * u y ∂μ.map B := by
    rw [← hd,Measure.integral_compProd hi]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => integral_const_mul (v x) (fun y => F y)
  have hw := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) w
  simp_rw [eqn,eqv] at hw
  exact hw
end PairGraph

/-- The probability normalization is local to the proof. The base can
be any finite measure space, including the zero measure. -/
theorem extract_pair [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y]
    [PolishSpace T] [BorelSpace T] [CompactSpace T] [Nonempty T]
    (μ : Measure X) [IsFiniteMeasure μ] {B : X → Y} (hB : Measurable B)
    (Z : ℕ → X → T) (hZ : ∀ n, Measurable (Z n)) :
    ∃ (s : ℕ → ℕ) (K : Kernel Y T), StrictMono s ∧ IsMarkovKernel K ∧ Across μ B (Z ∘ s) K := by
  by_cases h0 : μ univ = 0
  · have hμ := Measure.measure_univ_eq_zero.mp h0
    refine ⟨id,Kernel.const Y (Measure.dirac (Classical.arbitrary T)),strictMono_id,
      inferInstance,?_⟩
    intro g _ F
    simp [hμ]
  let a := μ univ
  have ht : a ≠ ∞ := measure_ne_top _ _
  let lam₀ := a⁻¹ • μ
  have : IsProbabilityMeasure lam₀ := by
    rw [isProbabilityMeasure_iff]
    exact ENNReal.inv_mul_cancel h0 ht
  obtain ⟨ν,s,hs,hlim,he⟩ := pairGraph_limit lam₀ hB Z hZ
  have h := pairGraph_stable lam₀ hB (Z ∘ s) (fun n => hZ (s n)) hlim he
  refine ⟨s,(ν : Measure (Y × T)).condKernel,hs,inferInstance,?_⟩
  intro g hg F
  have hg' : Integrable g (lam₀.map B) := by
    unfold lam₀
    rw [Measure.map_smul _ hB.aemeasurable]
    exact hg.smul_measure (ENNReal.inv_ne_top.mpr h0)
  have he' : a • lam₀ = μ := by
    unfold lam₀
    rw [smul_smul,ENNReal.mul_inv_cancel h0 ht,one_smul]
  have hu := (h g hg' F).const_smul a.toReal
  rw [← he',Measure.map_smul _ hB.aemeasurable]
  simp_rw [integral_smul_measure]
  exact hu

end LSV.Young
