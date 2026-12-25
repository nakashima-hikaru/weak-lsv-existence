module

public import LSV.GridLawEquation

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
namespace LSV.BernsteinGrid.Block
open Arrows
variable {ι : Type*} [Fintype ι] {N : ℕ} (B : Block ι N)

/-! # The identified joint masses from the generated transition rows. -/
open Split

def evolve (i : ι) (a : Node N → ℝ) (t : ℝ) (k : Node N) :=
  ∑ k₀, a k₀ * B.K i k₀ t k

theorem expand_action (i : ι) (a : Node N → ℝ) (u : ℝ) (k : Node N) :
    action (B.generator i) u (B.evolve i a u) k =
      ∑ k₀, a k₀ * action (B.generator i) u (B.K i k₀ u) k := by
  unfold action evolve
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem evolve_integrable (i : ι) (a : Node N → ℝ) :
    Integrable (fun u ↦ action (B.generator i) u (B.evolve i a u)) := by
  apply integrable_pi_iff.mpr
  intro k
  simp_rw [B.expand_action]
  exact integrable_finsetSum _ (fun k₀ _ ↦ (B.action_integrable i k₀ k).const_mul _)

theorem evolve_equation (i : ι) (a : Node N → ℝ) {t : ℝ} (ht : t ∈ Icc B.s B.b) :
    B.evolve i a t = a + ∫ u in B.s..t, action (B.generator i) u (B.evolve i a u) := by
  funext k
  rw [Pi.add_apply,intervalIntegral.integral_of_le ht.1]
  let f := fun u ↦ action (B.generator i) u (B.evolve i a u)
  have hi : IntegrableOn f (Ioc B.s t) := (B.evolve_integrable i a).integrableOn
  have he : (∫ u in Ioc B.s t, f u) k = ∫ u in Ioc B.s t, f u k :=
    ((ContinuousLinearMap.proj k : (Node N → ℝ) →L[ℝ] ℝ).integral_comp_comm
      (show Integrable f (volume.restrict (Ioc B.s t)) from hi)).symm
  change B.evolve i a t k = a k + (∫ u in Ioc B.s t, f u) k
  rw [he]
  unfold f
  simp_rw [B.expand_action]
  rw [integral_finsetSum _
    (f:=fun k₀ u ↦ a k₀ * action (B.generator i) u (B.K i k₀ u) k)
    (fun k₀ _ ↦ ((B.action_integrable i k₀ k).const_mul _).integrableOn)]
  unfold evolve
  simp_rw [B.K_equation i _ k ht,intervalIntegral.integral_of_le ht.1,mul_add,integral_const_mul]
  rw [Finset.sum_add_distrib]
  simp [atom_eq,mul_ite]

theorem transitions (i : ι) (a : Node N → ℝ) :
    Forward (B.generator i) B.s B.b a
      (fun t k ↦ ∑ k₀, a k₀ * B.K i k₀ t k) := by
  refine ⟨?_, fun _ ht ↦ B.evolve_equation i a ht⟩
  have hc := intervalIntegral.continuous_primitive
    (fun _ _ ↦ (B.evolve_integrable i a).intervalIntegrable) B.s
  exact (continuousOn_const.add hc.continuousOn).congr
    (fun _ ht ↦ B.evolve_equation i a ht)

theorem mass_law (i : ι) {t : ℝ} (ht : t ∈ Icc B.s B.b) (k : Node N) :
    ∑ k₀, B.m k₀ i * (B.law i).real {ω | atNode k₀ ω t = k} = B.n t k i := by
  simp_rw [← B.K_mass]
  exact B.identify i (B.transitions i (fun l ↦ B.m l i)) t ht k

theorem right_marginal {t : ℝ} (ht : t ∈ Icc B.s B.b) (k : Node N) :
    ∑ i, ∑ k₀, B.m k₀ i * (B.law i).real {ω | atNode k₀ ω t = k} = Q B.q N t k := by
  simp_rw [B.mass_law _ ht]
  exact B.solution.columns t ht k

end LSV.BernsteinGrid.Block
