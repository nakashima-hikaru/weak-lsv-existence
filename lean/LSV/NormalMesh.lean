module

public import TauCeti.Probability.Martingale.MaximalInequality.L2
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.UnitInterval
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Lemma 6.1. Nested grids and the eventual jump estimate

We implement the compensated Taylor calculation using deterministic
partitions. Compactness and the one-sided limits give a pathwise mesh
threshold. No deterministic modulus is required of the family of paths.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval
namespace LSV.NormalStep

def size (n : ℕ) : ℕ := 2^n

def h (n : ℕ) : ℝ := 1 / (size n : ℝ)

def node (n k : ℕ) : I :=
  ⟨min ((k:ℝ) * h n) 1, le_min (by unfold h size; positivity) zero_le_one, min_le_right _ _⟩

lemma size_pos (n : ℕ) : 0 < size n := by unfold size; positivity

lemma h_pos (n : ℕ) : 0 < h n := by unfold h size; positivity

lemma mass (n : ℕ) : (size n : ℝ) * h n = 1 := by
  have hh : (size n : ℝ) ≠ 0 := by exact_mod_cast (size_pos n).ne'
  unfold h
  exact mul_div_cancel₀ 1 hh

lemma h_zero : Tendsto h atTop (𝓝 0) := by
  have hf : h = fun n : ℕ ↦ ((2:ℝ)⁻¹)^n := by
    funext n
    simp [h, size, one_div, inv_pow]
  rw [hf]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma node_val {n k : ℕ} (hk : k ≤ size n) : (node n k : ℝ) = (k:ℝ) * h n := by
  apply min_eq_left
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (h_pos n).le).trans (mass n).le

@[simp] lemma node_start (n : ℕ) : node n 0 = 0 := by
  apply Subtype.ext
  rw [node_val (Nat.zero_le _)]
  simp

@[simp] lemma node_end (n : ℕ) : node n (size n) = 1 := by
  apply Subtype.ext
  rw [node_val le_rfl, mass]
  rfl

lemma node_mono (n : ℕ) : Monotone (node n) := by
  intro i j hij
  exact min_le_min (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (h_pos n).le) le_rfl

lemma node_refine (n k : ℕ) : node (n+1) (2*k) = node n k := by
  apply Subtype.ext
  simp only [node, h, size, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, pow_succ]
  congr 1
  ring

lemma node_step {n k : ℕ} (hk : k < size n) :
    (node n (k+1) : ℝ) - (node n k : ℝ) = h n := by
  rw [node_val hk, node_val hk.le, Nat.cast_succ]
  ring

lemma oscillation {u : I → ℝ} {e : ℝ} (he : 0 < e)
    (hc : IsCadlag u) (hj : ∀ t, |u t - Function.leftLim u t| ≤ e) :
    ∃ δ > 0, ∀ s t, dist s t < δ → |u s - u t| ≤ 2 * e := by
  let V (t : I) := {s : I | |u s - Function.leftLim u t| < e/2 ∨ |u s - u t| < e/2}
  have hi (t) : t ∈ interior (V t) := by
    rw [mem_interior_iff_mem_nhds, ← nhdsLT_sup_nhdsGE]
    have he' : 0 < e/2 := half_pos he
    constructor
    · filter_upwards [(hc.tendsto_nhdsLT_leftLim t) (Metric.ball_mem_nhds _ he')] with s hs
      exact Or.inl (by simpa only [mem_preimage, Metric.mem_ball, Real.dist_eq] using hs)
    · filter_upwards [(continuousWithinAt_Ioi_iff_Ici.mp (hc.isRightContinuous t)).tendsto (Metric.ball_mem_nhds _ he')] with s hs
      exact Or.inr (by simpa only [mem_preimage, Metric.mem_ball, Real.dist_eq] using hs)
  obtain ⟨δ,hδ,hb⟩ := lebesgue_number_lemma_of_metric (c := fun t ↦ interior (V t))
    isCompact_univ (fun _ ↦ isOpen_interior) (fun t _ ↦ mem_iUnion.mpr ⟨t, hi t⟩)
  refine ⟨δ,hδ,fun s t hst ↦ ?_⟩
  obtain ⟨v,hv⟩ := hb t (mem_univ t)
  have hs : s ∈ V v := interior_subset (hv (Metric.mem_ball.mpr hst))
  have ht : t ∈ V v := interior_subset (hv (Metric.mem_ball_self hδ))
  have h := abs_le.mp (hj v)
  rcases hs with hs|hs <;> rcases ht with ht|ht <;>
    have ha := abs_lt.mp hs <;> have hb' := abs_lt.mp ht <;>
    apply abs_le.mpr <;> constructor <;> linarith

lemma small_steps {u : I → ℝ} {e : ℝ} (he : 0 < e)
    (hc : IsCadlag u) (hj : ∀ t, |u t - Function.leftLim u t| ≤ e) :
    ∀ᶠ n in atTop, ∀ k < size n, |u (node n (k+1)) - u (node n k)| ≤ 2*e := by
  obtain ⟨δ,hδ,hb⟩ := oscillation he hc hj
  filter_upwards [h_zero.eventually (gt_mem_nhds hδ)] with n hn k hk
  apply hb
  rwa [Subtype.dist_eq, Real.dist_eq, node_step hk, abs_of_pos (h_pos _)]

end LSV.NormalStep
