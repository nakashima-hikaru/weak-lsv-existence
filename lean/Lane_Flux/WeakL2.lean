module

public import Lane_Flux.CellEnergy

@[expose] public section

/-!
# §5. Identifying the weak L² limit of the cell roots

For the whole sequence, not just a subsequence, convergence of all bounded
continuous pairings and the uniform L² bound imply convergence of the
pairing with every L² function. No Hilbert compactness axiom is used.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace LSV.BernsteinGrid

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

lemma pairing_approx {u f g : X → ℝ}
    (hu : MemLp u 2 μ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {K δ : ℝ} (hk : (∫ x, u x ^ 2 ∂μ) ≤ K) (hd : 0 < δ)
    (he : (∫ x, (f x - g x)^2 ∂μ) ≤ δ^2) :
    |(∫ x, u x * f x ∂μ) - (∫ x, u x * g x ∂μ)| ≤ δ * (K+1) := by
  have hfg : MemLp (fun x ↦ f x - g x) 2 μ := hf.sub hg
  have huf : Integrable (fun x ↦ u x * f x) μ := hu.integrable_mul hf
  have hug : Integrable (fun x ↦ u x * g x) μ := hu.integrable_mul hg
  have hi : Integrable (fun x ↦ u x * (f x - g x)) μ := hu.integrable_mul hfg
  rw [← integral_sub huf hug]
  simp only [← mul_sub]
  have ht : ∫ x, δ * |u x * (f x - g x)| ∂μ ≤
      ∫ x, δ^2 * u x^2 + (f x - g x)^2 ∂μ := by
    apply integral_mono (hi.abs.const_mul _) ((hu.integrable_sq.const_mul _).add hfg.integrable_sq)
    intro x
    change δ * |u x * (f x - g x)| ≤ δ^2 * u x^2 + (f x - g x)^2
    have hh : δ * |u x * (f x - g x)| = |δ * (u x * (f x - g x))| := by
      rw [abs_mul δ,abs_of_pos hd]
    rw [hh,abs_le]
    constructor <;> nlinarith only [sq_nonneg (δ*u x + (f x-g x)),
      sq_nonneg (δ*u x - (f x-g x)),sq_nonneg (δ*u x),sq_nonneg (f x-g x)]
  rw [integral_const_mul,integral_add (hu.integrable_sq.const_mul _) hfg.integrable_sq,
    integral_const_mul] at ht
  refine (abs_integral_le_integral_abs).trans ?_
  apply le_of_mul_le_mul_left _ hd
  linarith only [ht,he,mul_le_mul_of_nonneg_left hk (sq_nonneg δ)]

theorem L2_weak_of_bcf [TopologicalSpace X] [NormalSpace X] [BorelSpace X]
    [μ.WeaklyRegular] {u : ℕ → X → ℝ} {b : X → ℝ} {K : ℝ}
    (hb : MemLp b 2 μ) (hK : (∫ x, b x^2 ∂μ) ≤ K)
    (hseq : ∀ᶠ n in atTop, MemLp (u n) 2 μ ∧ (∫ x, u n x ^ 2 ∂μ) ≤ K)
    (ht : ∀ g : X →ᵇ ℝ, Tendsto (fun n ↦ ∫ x, u n x * g x ∂μ)
      atTop (𝓝 (∫ x, b x * g x ∂μ))) {f : X → ℝ} (hf : MemLp f 2 μ) :
    Tendsto (fun n ↦ ∫ x, u n x * f x ∂μ) atTop (𝓝 (∫ x, b x * f x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hk : 0 ≤ K := (integral_nonneg fun _ ↦ sq_nonneg _).trans hK
  let δ := ε/4/(K+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ*(K+1) = ε/4 := div_mul_cancel₀ _ (by positivity)
  have hf' : MemLp f (ENNReal.ofReal (2:ℝ)) μ := by simpa using hf
  obtain ⟨g,he,hg⟩ := hf'.exists_boundedContinuous_integral_rpow_sub_le
    (by norm_num : (0:ℝ) < 2) (by positivity : 0 < δ^2)
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at he
  have hg' : MemLp (fun x ↦ g x) 2 μ := by simpa using hg
  have hb' := pairing_approx hb hf hg' hK hd he
  filter_upwards [hseq, Metric.tendsto_nhds.mp (ht g) (ε/4) (by positivity)] with n hn hng
  have hu' := pairing_approx hn.1 hf hg' hn.2 hd he
  rw [Real.dist_eq] at hng ⊢
  rw [abs_le] at hu' hb'
  rw [abs_lt] at hng ⊢
  constructor <;> linarith only [hng,hu',hb',hd',hε]

end LSV.BernsteinGrid
