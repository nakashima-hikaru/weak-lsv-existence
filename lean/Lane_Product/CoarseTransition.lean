module

public import Lane_Product.CoarseBlock

@[expose] public section

/-!
# Arbitrary initial submasses from the segment forward laws.

The same transition matrix is used for the original and weighted
submasses. Domination therefore follows from positivity and the
identification theorem for the unweighted equation.
-/
noncomputable section
open MeasureTheory Filter Set
namespace LSV.ProductMeasure
open BernsteinGrid Split

variable {ι : Type*} [Fintype ι] {N : ℕ} {B : Block ι N}

namespace Coarse

variable {K : ι → Node N → ℝ → Node N → ℝ}
  {a : Node N → ι → ℝ}

def evolve (K : ι → Node N → ℝ → Node N → ℝ) (a : Node N → ι → ℝ)
    (i : ι) (t : ℝ) (k : Node N) := ∑ k₀, a k₀ i * K i k₀ t k

theorem subflow_of_transitions
    (hk : ∀ i k₀, ∀ t ∈ Icc B.s B.b, ∀ k, 0 ≤ K i k₀ t k)
    (hf : ∀ i (u : Node N → ℝ), Forward (B.generator i) B.s B.b u
      (fun t k => ∑ k₀, u k₀ * K i k₀ t k))
    (ha : ∀ k i, a k i ∈ Icc 0 (B.m k i)) :
    Subflow B (evolve K a) := by
  constructor
  · intro t ht k i
    refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (ha j i).1 (hk i j t ht k),?_⟩
    rw [← B.identify i (hf i (fun l => B.m l i)) t ht k]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (ha j i).2 (hk i j t ht k)
  · intro i
    have h : Forward (B.generator i) B.s B.b (fun k => a k i) (evolve K a i) :=
      hf i (fun k => a k i)
    have he : evolve K a i B.s = fun k => a k i := by
      simpa using h.2 B.s ⟨le_rfl,B.le⟩
    rw [he]
    exact h

end Coarse

theorem NodeEvolution.restrict {L : ℝ → Measure ℝ} {n P : ℝ → Node N → ℝ}
    {s b t u : ℝ} (h : NodeEvolution N L n P s b)
    (hst : s ≤ t) (htu : t ≤ u) (hub : u ≤ b) :
    NodeEvolution N L n P t u := by
  constructor
  · intro k
    apply (h.ac k).mono
    rw [uIcc_of_le htu,uIcc_of_le (hst.trans (htu.trans hub))]
    exact Icc_subset_Icc hst hub
  · exact (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hst hub) le_rfl)) h.flow

namespace Coarse
open Forward

variable {W : ι → ℝ → Node N → ℝ}
  {Qh Fh Hh r p S G : Point → ℝ} {t u : ℝ}

/-- Identify the rows and fields on this subinterval. The representation
allows time-null changes, unlike pointwise identities for CDF endpoints. -/
def Presents (B : Block ι N) (W : ι → ℝ → Node N → ℝ)
    (Qh Fh Hh r p : Point → ℝ) (t u : ℝ) :=
  ∀ᵐ b ∂volume.restrict (Ioc t u), ∀ y,
    Qh (b,y) = qGrid N B.q (b,y) ∧ Fh (b,y) = fGrid N B.L (b,y) ∧
    Hh (b,y) = hGrid N B.L (b,y) ∧ r (b,y) = nodeRow N (ordinary B W) (b,y) ∧
    p (b,y) = nodeRow N (biased B W) (b,y)

theorem subflow_dynamics (h : Subflow B W) (hst : B.s ≤ t) (htu : t ≤ u) (hub : u ≤ B.b)
    (hc : Presents B W Qh Fh Hh r p t u)
    (hS : ∀ b ∈ Icc t u, ∀ y, S (b,y) = cumSlice N (extend (total W b)) y)
    (hG : ∀ x : Point, G x = S (x.1,x.2+(N:ℝ)⁻¹)) :
    Dynamics Qh Fh Hh r p S G (N:ℝ)⁻¹ t u := by
  have hn : CellFields N B.q B.L (total W) (ordinary B W) (biased B W) Qh Fh Hh r p t u := by
    refine ⟨?_,hc⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
    exact ordinary_id W (Icc_subset_Icc hst hub (Ioc_subset_Icc_self hb))
  exact (h.node_evolution.restrict hst htu hub).dynamics htu B.input.positive_degree hn hS hG

end Coarse
end LSV.ProductMeasure
