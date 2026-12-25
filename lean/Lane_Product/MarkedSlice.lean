module

public import Lane_Product.CellRepresentation

@[expose] public section

/-!
# §8. The two rates under a marked node observation.

The conditional split weights are exactly those in the nonlinear
Bernstein block. No comparison between two conditional means is used.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace LSV.ProductMeasure.Spread
open BernsteinGrid Coarse Split

variable {N : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
  {K : Ω → Node N} {I : Ω → ι} {z : Ω → ℝ} {W : ι → ℝ → Node N → ℝ}
  {B : Block ι N} {t : ℝ}

structure MarkedSlice (P : Measure Ω) (K : Ω → Node N) (I : Ω → ι) (z : Ω → ℝ)
    (W : ι → ℝ → Node N → ℝ) (t : ℝ) : Prop where
  sets : ∀ k i, MeasurableSet {w | K w = k ∧ I w = i}
  integrable : Integrable z P
  mass : ∀ k i, W i t k = ∫ w in {w | K w = k ∧ I w = i}, z w ∂P

theorem MarkedSlice.charge (h : MarkedSlice P K I z W t)
    {d : Ω → ℝ} {a : Node N → ι → ℝ}
    (hd : ∀ᵐ w ∂P, d w = a (K w) (I w)) (k : Node N) :
    massAt P K (fun w => d w * z w) k = ∑ i, a k i * W i t k := by
  classical
  let f := fun i : ι => {w | K w = k ∧ I w = i}.indicator z
  have hi (i) : Integrable (f i) P := h.integrable.indicator (h.sets k i)
  have ht : massAt P K (fun w => d w * z w) k =
      ∫ w, ∑ i, a k i * f i w ∂P := by
    apply integral_congr_ae
    filter_upwards [hd] with w hw
    by_cases he : K w = k
    · rw [ite_eq_left he,Finset.sum_eq_single_of_mem (I w) (Finset.mem_univ _)]
      · simp [f,he,hw]
      · intro i _ hi'
        simp [f,hi'.symm]
    · simp [he,f]
  rw [ht,integral_finsetSum _ (fun i _ => (hi i).const_mul (a k i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.mass k i,integral_const_mul]
  simp only [f,integral_indicator (h.sets k i)]

theorem MarkedSlice.total (h : MarkedSlice P K I z W t) (k : Node N) :
    massAt P K z k = Coarse.total W t k := by
  simpa only [one_mul,Coarse.total] using h.charge
    (d := fun _ => 1) (a := fun _ _ => 1) (Eventually.of_forall fun _ => rfl) k

def baseline (B : Block ι N) (t : ℝ) (k : Node N) :=
  refSpeed (N:ℝ)⁻¹ (H (B.L t) N k) (Q B.q N t k)

theorem MarkedSlice.reference (h : MarkedSlice P K I z W t) (ht : t ∈ Icc B.s B.b)
    {d : Ω → ℝ} {r : ℝ → ℝ} (hd : ∀ᵐ w ∂P, d w = baseline B t (K w))
    (hr : ∀ k : Node N, ∀ y ∈ cell N k.val, r y = ordinary B W t k) :
    CellCharge P K (fun w => d w*z w) (H (B.L t) N) r := by
  intro k y hy
  rw [hr k y hy, h.charge (a := fun k _ => baseline B t k) hd k,← Finset.mul_sum]
  change _ = (N:ℝ) * (baseline B t k * Coarse.total W t k)
  rw [ordinary_id W ht k,baseline,refSpeed]
  have hq := B.positive ht k
  have hn : (N:ℝ) ≠ 0 := B.degree.ne'
  field_simp

theorem MarkedSlice.actual (h : MarkedSlice P K I z W t) (ht : t ∈ Icc B.s B.b)
    {d : Ω → ℝ} {p : ℝ → ℝ} (hd : ∀ᵐ w ∂P, d w = B.raw t (K w) (I w))
    (hp : ∀ k : Node N, ∀ y ∈ cell N k.val, p y = biased B W t k) :
    CellCharge P K (fun w => d w*z w) (H (B.L t) N) p := by
  intro k y hy
  have hq := B.positive ht k
  have he (i) : B.raw t k i * W i t k =
      (N:ℝ)⁻¹ * H (B.L t) N k * (B.v i * W i t k / weight B.v (B.n t k)) := by
    rw [Block.raw,drift_cancel hq]
    ring
  rw [hp k y hy,h.charge hd k]
  simp only [he,← Finset.mul_sum,← Finset.sum_div]
  change _ = (N:ℝ) * ((N:ℝ)⁻¹ * H (B.L t) N k * biased B W t k)
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ B.degree.ne',one_mul]

end LSV.ProductMeasure.Spread
