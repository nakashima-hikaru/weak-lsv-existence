module

public import LSV.GridSplitEquation
public import LSV.SplitRates

@[expose] public section

/-! # §5. A deterministic segment with all nonlinear coefficients fixed -/
noncomputable section
open MeasureTheory Filter Set
namespace LSV.BernsteinGrid
open Split

structure Block (ι : Type*) [Fintype ι] (N : ℕ) where
  q : ℝ → ProbabilityMeasure ℝ
  L : ℝ → Measure ℝ
  T : ℝ
  input : Input q L T N
  s : ℝ
  b : ℝ
  start : 0 ≤ s
  le : s ≤ b
  stop : b ≤ T
  v : ι → ℝ
  hv : ∀ i, 0 < v i
  i₀ : ι
  m : Node N → ι → ℝ
  n : ℝ → Node N → ι → ℝ
  solution : Solves v (D L N) (Q q N) s b m n

namespace Block
variable {ι : Type*} [Fintype ι] {N : ℕ}

def create {q : ℝ → ProbabilityMeasure ℝ} {L : ℝ → Measure ℝ} {T s b : ℝ}
    (P : Input q L T N) (hs : 0 ≤ s) (hsb : s ≤ b) (hb : b ≤ T)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (i₀ : ι)
    {m : Node N → ι → ℝ} (hm : 0 ≤ m) (hm' : ∀ k, ∑ i, m k i = Q q N s k) :
    Block ι N where
  q := q
  L := L
  T := T
  input := P
  s := s
  b := b
  start := hs
  le := hsb
  stop := hb
  v := v
  hv := hv
  i₀ := i₀
  m := m
  n := (P.grid_exists hs hsb hb hv i₀ hm hm').choose
  solution := (P.grid_exists hs hsb hb hv i₀ hm hm').choose_spec.1

variable (B : Block ι N) {t : ℝ}

include B
lemma degree : 0 < (N:ℝ) := by exact_mod_cast B.input.positive_degree

lemma mesh : (N:ℝ)⁻¹ ∈ Ioc (0:ℝ) 1 :=
  ⟨inv_pos.mpr B.degree, inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N from B.input.positive_degree))⟩

lemma site_mem (k : Node N) : site N k ∈ Icc (0:ℝ) 1 := site_bound B.input.positive_degree k

lemma positive (ht : t ∈ Icc B.s B.b) (k : Node N) :
    0 < Q B.q N t k := by
  obtain ⟨c,hc,h⟩ := B.input.Q_lower B.start B.le B.stop
  exact hc.trans_le (h _ ht k)

lemma probability (ht : t ∈ Icc B.s B.b) :
    ∑ k, ∑ i, B.n t k i = 1 := by
  simp_rw [B.solution.columns t ht]
  exact B.input.Q_sum (Icc_subset_Icc B.start B.stop ht)

lemma weight_cont (k : Node N) :
    ContinuousOn (fun x ↦ weight B.v (B.n x k)) (Icc B.s B.b) := by
  have h (i : ι) := (ac_cell B.solution.ac k i).continuousOn.mono Icc_subset_uIcc
  exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul (h i)

def vmean (t : ℝ) (k : Node N) := mean (Q B.q N t k) B.v (B.n t k)

lemma vmean_pos (ht : t ∈ Icc B.s B.b) (k : Node N) :
    0 < B.vmean t k := mean_pos (B.positive ht k) (B.solution.positive _ ht k)

lemma vmean_identity (ht : t ∈ Icc B.s B.b) (k : Node N) :
    Q B.q N t k * B.vmean t k = ∑ i, B.v i * B.n t k i :=
  mean_weight (B.positive ht k) _ _

lemma vmean_mem (ht : t ∈ Icc B.s B.b) (k : Node N) {w W : ℝ}
    (hv : ∀ i, B.v i ∈ Icc w W) : B.vmean t k ∈ Icc w W :=
  mean_bounds (B.positive ht k) (B.solution.nonneg t ht k) (B.solution.columns t ht k) hv

def raw (t : ℝ) (k : Node N) (i : ι) :=
  drift (N:ℝ)⁻¹ (H (B.L t) N k) (Q B.q N t k) B.v (B.n t k) i

lemma raw_zero (t : ℝ) : B.raw t 0 = 0 := by
  funext i
  simp [raw,drift,refSpeed,H0]

theorem projection (ht : t ∈ Icc B.s B.b) (k : Node N) :
    ∑ i, B.n t k i * B.raw t k i = (N:ℝ)⁻¹ * H (B.L t) N k :=
  speed_projection (B.positive ht k) (B.solution.positive _ ht k) _ _

lemma raw_nonneg : ∀ᵐ t ∂volume.restrict (Icc B.s B.b), ∀ k i, 0 ≤ B.raw t k i := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,B.input.on_block B.start B.stop] with t ht hH
  exact fun k i ↦ drift_nonneg B.mesh.1.le (hH k) (B.positive ht k)
    (B.solution.positive _ ht k) (B.hv i).le

lemma raw_int (k : Node N) (i : ι) : IntegrableOn (fun t ↦ B.raw t k i) (Icc B.s B.b) := by
  have hf := (B.input.H_restrict B.start B.stop k).const_mul (N:ℝ)⁻¹
  have hg : ContinuousOn (fun t ↦ B.v i / weight B.v (B.n t k)) (Icc B.s B.b) :=
    continuousOn_const.div (B.weight_cont k) (fun t ht ↦ (B.solution.positive _ ht k).ne')
  apply (IntegrableOn.mul_continuousOn hf hg isCompact_Icc).congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (drift_cancel (B.positive ht k) _ _ _ _ _).symm

end Block
end LSV.BernsteinGrid
