module

public import Lane_Product.CellDynamics
public import LSV.GridForward

@[expose] public section

/-!
# Coarse, past-measurable weights in a fine block.

The old label need not be a function of the current finite state.
Its sub-probability rows may have arbitrary initial masses, subject
to domination by the current rows and the linear forward equation.
The denominator below is that of the *unweighted* split solution.
-/
noncomputable section
open MeasureTheory Filter Set
namespace LSV.ProductMeasure.Coarse
open BernsteinGrid Split

variable {ι : Type*} [Fintype ι] {N : ℕ} {B : Block ι N}
  {W : ι → ℝ → Node N → ℝ} {t : ℝ}

def total (W : ι → ℝ → Node N → ℝ) (t : ℝ) (k : Node N) := ∑ i, W i t k

def ordinary (B : Block ι N) (W : ι → ℝ → Node N → ℝ) (t : ℝ) (k : Node N) :=
  total W t k / Q B.q N t k

def biased (B : Block ι N) (W : ι → ℝ → Node N → ℝ) (t : ℝ) (k : Node N) :=
  weight B.v (fun i => W i t k) / weight B.v (B.n t k)

structure Subflow (B : Block ι N) (W : ι → ℝ → Node N → ℝ) : Prop where
  bound : ∀ t ∈ Icc B.s B.b, ∀ k i, W i t k ∈ Icc 0 (B.n t k i)
  linear : ∀ i, Forward (B.generator i) B.s B.b (W i B.s) (W i)

theorem subflow_full (B : Block ι N) : Subflow B B.slice := by
  refine ⟨fun t ht k i => ⟨B.solution.nonneg t ht k i,le_rfl⟩,fun i => ?_⟩
  have hm : B.slice i B.s = fun k => B.m k i := by
    funext k
    simp [Block.slice,B.solution.start]
  rw [hm]
  exact B.linear_forward i

theorem ordinary_id (W : ι → ℝ → Node N → ℝ) (ht : t ∈ Icc B.s B.b) (k : Node N) :
    total W t k = Q B.q N t k * ordinary B W t k := by
  rw [ordinary,mul_div_cancel₀ _ (B.positive ht k).ne']

theorem Subflow.rows (h : Subflow B W) (ht : t ∈ Icc B.s B.b) (k : Node N) :
    ordinary B W t k ∈ Icc 0 1 ∧ biased B W t k ∈ Icc 0 1 := by
  have hq := B.positive ht k
  have hw := B.solution.positive t ht k
  refine ⟨⟨div_nonneg (Finset.sum_nonneg (fun i _ => (h.bound _ ht k i).1)) hq.le,
    (div_le_one hq).mpr ?_⟩, ⟨div_nonneg ?_ hw.le,(div_le_one hw).mpr ?_⟩⟩
  · rw [← B.solution.columns t ht k]
    exact Finset.sum_le_sum fun i _ => (h.bound _ ht k i).2
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (B.hv i).le (h.bound _ ht k i).1
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (h.bound _ ht k i).2 (B.hv i).le

theorem Subflow.ac_derivative (h : Subflow B W) (i : ι) :
    AbsolutelyContinuousOnInterval (W i) B.s B.b ∧
    ∀ᵐ t ∂volume.restrict (Icc B.s B.b), HasDerivAt (W i)
      (action (B.generator i) t (W i t)) t :=
  (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral B.le
    ((linear_field B.le (B.generator_integrable i)).integrableOn_comp (h.linear i).1)).mpr
    (h.linear i).2

theorem Subflow.ac (h : Subflow B W) (k : Node N) :
    AbsolutelyContinuousOnInterval (fun t => total W t k) B.s B.b := by
  classical
  have hs (s : Finset ι) : AbsolutelyContinuousOnInterval
      (fun t => ∑ i ∈ s, W i t k) B.s B.b := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    | @insert i s hi ih =>
      have hi' : AbsolutelyContinuousOnInterval (fun t => W i t k) B.s B.b :=
        (LipschitzWith.eval (α := fun _ : Node N => ℝ) k).comp_absolutelyContinuousOnInterval (h.ac_derivative i).1
      simpa only [Finset.sum_insert hi,Pi.add_def] using (hi'.add ih)
  exact hs Finset.univ

theorem scale_down {a d v S n w : ℝ} (hn : w ∈ Icc 0 n)
    (he : a * n = d * (v * n / S)) : a * w = d * (v * w / S) := by
  by_cases h₀ : n = 0
  · have hw : w = 0 := le_antisymm (hn.2.trans_eq h₀) hn.1
    simp [hw]
  apply mul_right_cancel₀ h₀
  calc
    a*w*n = (a*n)*w := by ring
    _ = d * (v*n/S)*w := by rw [he]
    _ = d * (v*w/S)*n := by ring

theorem Subflow.rate_sum (h : Subflow B W) :
    ∀ᵐ t ∂volume.restrict (Icc B.s B.b), ∀ k : Node N,
      ∑ i, action (B.generator i) t (W i t) k =
      splitEdge (B.L t) (biased B W t) (k.val+1) - splitEdge (B.L t) (biased B W t) k.val := by
  filter_upwards [B.contribution,ae_restrict_mem measurableSet_Icc] with t he ht
  intro k
  simp only [action]
  rw [Finset.sum_comm,← splitEdge_balance B.L]
  refine Finset.sum_congr rfl fun l _ => ?_
  have aux (i : ι) : B.generator i t k l * W i t l =
      D B.L N t k l * (B.v i * W i t l / weight B.v (B.n t l)) :=
    scale_down (h.bound t ht l i) (he i k l)
  simp only [aux, ← Finset.mul_sum, ← Finset.sum_div,biased,weight]

theorem Subflow.node_evolution (h : Subflow B W) :
    NodeEvolution N B.L (total W) (biased B W) B.s B.b := by
  refine ⟨h.ac, ?_⟩
  apply (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self (le_refl (volume : Measure ℝ))))
  have hd := ae_all_iff.mpr (fun i => (h.ac_derivative i).2)
  filter_upwards [hd,h.rate_sum] with t ht he
  intro k
  rw [← he]
  exact HasDerivAt.fun_sum (u := Finset.univ) (A := fun i t => W i t k)
    (A' := fun i => action (B.generator i) t (W i t) k)
    fun i _ => hasDerivAt_pi.mp (ht i) k

end LSV.ProductMeasure.Coarse
