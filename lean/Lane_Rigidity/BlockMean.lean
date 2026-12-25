/-
Actual grid rows: first moment, ordinary tests, size-biased tests.
These are pointwise on every active cell. Off the grid both kernels
are δ₁; no arbitrary value is inserted in a denominator.
-/
module

public import Lane_Rigidity.BlockKernel

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.GridKernel
open Young BernsteinGrid RigidityGrid RateControl

variable {κ ι : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  [Fintype ι] {N : ℕ} {R : Reference}
  (G : Blocks R N κ ι) {t : ℝ}

variable {x : ST} {k : Node N}

theorem row_test (hk : x ∈ gridSet k) (f : V → ℝ) :
    kernelTest (row G) f x =
      (∑ i, (G.block x.1).n x.1 k i * f (label G x.1 i)) / Q R.q N x.1 k := by
  rw [kernelTest,row_on G hk,splitRow,atom_test _ (massAt_nn G hk.1 k),Finset.sum_div]
  simp_rw [massAt_eq G hk.1,div_mul_eq_mul_div]

theorem moment_on (hk : x ∈ gridSet k) :
    firstMoment (row G) x = ENNReal.ofReal (G.mean x.1 k) := by
  rw [firstMoment,row_on G hk,splitRow,atom_moment _ (massAt_nn G hk.1 k)]
  congr 1
  simp_rw [massAt_eq G hk.1,div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  apply (div_eq_iff (R.Q_pos hk.1 k).ne').mpr
  rw [mul_comm (G.mean _ _),← G.weight hk.1]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem moment_off (hx : ¬ ∃ k : Node N, x ∈ gridSet k) :
    firstMoment (row G) x = 1 := by
  rw [firstMoment,row_off G hx,unitRow,lintegral_dirac]
  exact ENNReal.ofReal_one

theorem moment_valid (x : ST) :
    0 < firstMoment (row G) x ∧ firstMoment (row G) x < ⊤ := by
  by_cases h : ∃ k : Node N, x ∈ gridSet k
  · obtain ⟨k,hk⟩ := h
    rw [moment_on G hk]
    exact ⟨ENNReal.ofReal_pos.mpr (G.mean_pos hk.1 k), ENNReal.ofReal_lt_top⟩
  · rw [moment_off G h]
    exact ⟨zero_lt_one,ENNReal.one_lt_top⟩

theorem bias_off (hx : ¬ ∃ k : Node N, x ∈ gridSet k) :
    biasKernel (row G) x = unitRow := by
  change biasMeasure (row G) x = unitRow
  rw [biasMeasure,ite_eq_left (moment_valid G x),moment_off G hx,inv_one,one_smul,
    row_off G hx,unitRow,dirac_withDensity]
  change ENNReal.ofReal 1 • _ = _
  rw [ENNReal.ofReal_one,one_smul]

theorem row_bias_test (hk : x ∈ gridSet k) (f : V → ℝ) :
    kernelTest (biasKernel (row G)) f x =
      (∑ i, (G.block x.1).v i * ((G.block x.1).n x.1 k i * f (label G x.1 i))) /
        Split.weight (G.block x.1).v ((G.block x.1).n x.1 k) := by
  have hw : Split.weight (G.block x.1).v ((G.block x.1).n x.1 k) =
      Q R.q N x.1 k * G.mean x.1 k := G.weight hk.1 _
  rw [bias_test (moment_valid G x),row_test G hk,moment_on G hk,
    ENNReal.toReal_ofReal (G.mean_pos hk.1 _).le,div_div,hw]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def rowMean (x : ST) := (firstMoment (row G) x).toReal

theorem rowMean_meas : Measurable (rowMean G) :=
  (firstMoment_measurable (row G)).ennreal_toReal

theorem rowMean_cellwise (hN : 0 < N) : Cellwise N (rowMean G) :=
  row_cellwise G hN (fun μ => (∫⁻ y, ENNReal.ofReal y.val ∂μ).toReal)

theorem rowMean_site (hN : 0 < N) (ht : t ∈ Icc (0:ℝ) 1) (k : Node N) :
    rowMean G (t,site N k) = G.mean t k := by
  rw [rowMean,moment_on G (spread_site hN ht k)]
  exact ENNReal.toReal_ofReal (G.mean_pos ht k).le

end LSV.GridKernel
