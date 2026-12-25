module

public import LSV.GridCloud

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
namespace LSV.BernsteinGrid.Block
open Arrows
variable {ι : Type*} [Fintype ι] {N : ℕ} (B : Block ι N)

/-! # The actual transition rows of a fixed-label segment. -/

theorem atom_nonneg (k l : Node N) : 0 ≤ atom k l := by
  rw [atom_eq]
  split <;> norm_num

theorem atom_le (k l : Node N) : atom k l ≤ 1 := by
  rw [atom_eq]
  split <;> norm_num

theorem atom_abs (k l : Node N) : |atom k l| ≤ 1 := by
  rw [abs_of_nonneg (atom_nonneg _ _)]
  exact atom_le _ _

theorem atom_event (k₀ : Node N) (t : ℝ) (k : Node N) :
    Measurable (fun ω ↦ atom k (atNode k₀ ω t)) :=
  (show Measurable (atom k) from Measurable.of_discrete).comp
    ((atNode_meas k₀).comp (measurable_id'.prodMk (measurable_const (a:=t))))

theorem atom_int (i : ι) (k₀ : Node N) (t : ℝ) (k : Node N) :
    Integrable (fun ω ↦ atom k (atNode k₀ ω t)) (B.law i) :=
  (integrable_const (1:ℝ)).mono' (atom_event k₀ t k).aestronglyMeasurable
    (ae_of_all _ (fun _ ↦ by rw [Real.norm_eq_abs];exact atom_abs _ _))

def K (i : ι) (k₀ : Node N) (t : ℝ) (k : Node N) :=
  ∫ ω, atom k (atNode k₀ ω t) ∂B.law i

theorem K_nonnegative (i : ι) (k₀ : Node N) (t : ℝ) (k : Node N) :
    0 ≤ B.K i k₀ t k := integral_nonneg (fun _ ↦ atom_nonneg _ _)

theorem K_le (i : ι) (k₀ : Node N) (t : ℝ) (k : Node N) :
    B.K i k₀ t k ≤ 1 := by
  calc
    B.K i k₀ t k ≤ ∫ _ : Cloud N, (1:ℝ) ∂B.law i :=
      integral_mono (B.atom_int i k₀ t k) (integrable_const _) (fun _ ↦ atom_le _ _)
    _ = _ := by simp

theorem K_meas (i : ι) (k₀ k : Node N) :
    Measurable (fun t ↦ B.K i k₀ t k) := by
  have hm : Measurable
      (Function.uncurry (fun t ω ↦ atom k (atNode k₀ ω t))) :=
    (show Measurable (atom k) from Measurable.of_discrete).comp
      ((atNode_meas k₀).comp measurable_swap)
  exact (hm.stronglyMeasurable.integral_prod_right (ν:=B.law i)).measurable

theorem K_mass (i : ι) (k₀ : Node N) (t : ℝ) (k : Node N) :
    B.K i k₀ t k = (B.law i).real {ω | atNode k₀ ω t = k} := by
  have hm : Measurable (fun ω ↦ atNode k₀ ω t) :=
    (atNode_meas k₀).comp (measurable_id'.prodMk measurable_const)
  have h : MeasurableSet {ω | atNode k₀ ω t = k} := measurableSet_eq_fun hm measurable_const
  have he : (fun ω ↦ atom k (atNode k₀ ω t)) =
      {ω | atNode k₀ ω t = k}.indicator (fun _ ↦ (1:ℝ)) := by
    funext ω
    simp [indicator_apply,atom_eq]
  rw [K,he,integral_indicator h,setIntegral_const,smul_eq_mul,mul_one]

theorem generator_int (i : ι) (k l : Node N) :
    Integrable (fun u ↦ B.generator i u k l) :=
  ((B.plus_int l i).mul_const _).add ((B.minus_int l i).mul_const _)

theorem generator_meas (i : ι) (k l : Node N) :
    Measurable (fun u ↦ B.generator i u k l) :=
  ((B.plus_meas l i).mul measurable_const).add ((B.minus_meas l i).mul measurable_const)

theorem generator_atom (i : ι) (t : ℝ) (k l : Node N) :
    B.generator i t k l = ∑ j, B.generator i t k j * atom j l := by
  simp [atom_eq,mul_ite]

theorem expected_generator (i : ι) (k₀ : Node N) (u : ℝ) (k : Node N) :
    (∫ ω, B.generator i u k (atNode k₀ ω u) ∂B.law i) =
      Split.action (B.generator i) u (B.K i k₀ u) k := by
  have he := fun ω : Cloud N ↦ B.generator_atom i u k (atNode k₀ ω u)
  rw [funext he, integral_finsetSum Finset.univ
    (f:=fun j ω ↦ B.generator i u k j * atom j (atNode k₀ ω u))
    (fun j _ ↦ (B.atom_int i k₀ u j).const_mul _)]
  simp [integral_const_mul,Split.action,K]

end LSV.BernsteinGrid.Block
