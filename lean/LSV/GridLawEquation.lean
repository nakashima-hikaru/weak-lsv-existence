module

public import LSV.GridTransition

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
namespace LSV.BernsteinGrid.Block
open Arrows
variable {ι : Type*} [Fintype ι] {N : ℕ} (B : Block ι N)

/-! # Expectations under the actual finite clock law solve the forward equations. -/

theorem generator_joint (i : ι) (k₀ k : Node N) (D : Set ℝ) :
    Integrable (Function.uncurry (fun ω u ↦ B.generator i u k (atNode k₀ ω u)))
      ((B.law i).prod (volume.restrict D)) := by
  let f (j : Node N) (z : Cloud N × ℝ) :=
    B.generator i z.2 k j * atom j (atNode k₀ z.1 z.2)
  have hi : ∀ j, Integrable (f j) ((B.law i).prod (volume.restrict D)) := by
    intro j
    have h : Measurable (fun z : Cloud N × ℝ ↦ atom j (atNode k₀ z.1 z.2)) :=
      (show Measurable (atom j) from Measurable.of_discrete).comp (atNode_meas k₀)
    exact ((B.generator_int i k j).integrableOn.comp_snd (B.law i)).mul_bdd
      h.aestronglyMeasurable (ae_of_all _ (fun _ ↦ by rw [Real.norm_eq_abs]; exact atom_abs _ _))
  refine (integrable_finsetSum Finset.univ (f := f) (fun j _ ↦ hi j)).congr ?_
  exact ae_of_all _ fun z ↦ (B.generator_atom i z.2 k (atNode k₀ z.1 z.2)).symm

theorem action_integrable (i : ι) (k₀ k : Node N) :
    Integrable (fun u ↦ Split.action (B.generator i) u (B.K i k₀ u) k) := by
  apply integrable_finsetSum
  intro l _
  apply (B.generator_int i k l).mul_bdd (B.K_meas i k₀ l).aestronglyMeasurable (c:=1)
  exact ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (B.K_nonnegative i k₀ u l)]; exact B.K_le i k₀ u l

theorem K_equation (i : ι) (k₀ k : Node N) {t : ℝ} (ht : t ∈ Icc B.s B.b) :
    B.K i k₀ t k = atom k k₀ +
      ∫ u in B.s..t, Split.action (B.generator i) u (B.K i k₀ u) k := by
  let D := Ioc B.s t
  have hj := B.generator_joint i k₀ k D
  have hm := ((B.good_atom i k₀ k).stop measurable_fst t).centered
  let F := fun ω ↦ ∫ u in D, B.generator i u k (atNode k₀ ω u)
  have hF : Integrable F (B.law i) := hj.integral_prod_left
  have eF : (∫ ω, F ω ∂B.law i) =
      ∫ u in B.s..t, Split.action (B.generator i) u (B.K i k₀ u) k := by
    unfold F
    rw [integral_integral_swap hj, intervalIntegral.integral_of_le ht.1]
    exact integral_congr_ae (ae_of_all _ (fun u ↦ B.expected_generator i k₀ u k))
  let M := paid Prod.fst (B.marks i).clock (obs k₀ (atom k)) t
  have hM : Integrable M (B.law i) := hm.1
  have eM : (∫ ω, M ω ∂B.law i) = 0 := hm.2
  have e : B.K i k₀ t k = ∫ ω, atom k k₀ + (M ω + F ω) ∂B.law i := by
    apply integral_congr_ae
    filter_upwards [B.no_ties i] with ω hω
    have h : F ω = compensator Prod.fst (B.marks i).clock (obs k₀ (atom k)) t ω :=
      (B.atom_projection i k₀ k ω ht.2).symm
    rw [obs_jump k₀ (atom k) ω hω t, h]
    unfold M paid comp compensator
    rw [sub_add_cancel]
    rfl
  rw [e, integral_add (integrable_const (atom k k₀)) (show Integrable (fun ω ↦ M ω + F ω) (B.law i) from hM.add hF), integral_add hM hF,
    eM,eF,integral_const]
  simp

end LSV.BernsteinGrid.Block
