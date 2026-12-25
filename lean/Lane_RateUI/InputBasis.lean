module

public import Lane_Identification.ProductIncrement
public import Lane_RateUI.Past

@[expose] public section

/-! §6. An actual independent input extension, with no additional Brownian
existence assumption: take an independent copy of the given market noise.
Any projection u·B+c B⊥ has a fresh increment for the product filtration. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval
namespace LSV.RateControl
open LSV.Statement LSV.Identification
namespace Input

variable {d r : ℕ} {D : Data d r}

abbrev State (d r : ℕ) := Vec d × Vec r × ℝ
abbrev Trail (d r : ℕ) := C(I,State d r)
abbrev hist (d r : ℕ) := Past.canonical (State d r)

def linear (u : Vec r) (c : ℝ) (z : State d r) : ℝ :=
  dot u z.2.1 + c * z.2.2

lemma linear_cont (u : Vec r) (c : ℝ) : Continuous (linear (d:=d) u c) := by
  unfold linear dot
  fun_prop

lemma diagonal (u : Vec r) : 0 ≤ dot u u := by
  unfold dot
  exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

def blend (ρ : Vec r) := Real.sqrt (1 - dot ρ ρ)

def mixed (ρ : Vec r) (w : ℝ) (u : Vec r) : Vec r := fun i => w * ρ i + u i

lemma mix_linear (ρ : Vec r) (w : ℝ) (u : Vec r) (z : State d r) :
    linear (mixed ρ w u) (w * blend ρ) z =
      w * linear ρ (blend ρ) z + dot u z.2.1 := by
  simp only [linear,mixed,dot,add_mul,Finset.sum_add_distrib,
    mul_assoc,←Finset.mul_sum]
  ring

lemma mix_variance (ρ : Vec r) (hρ : dot ρ ρ ≤ 1) (w : ℝ) (u : Vec r) :
    dot (mixed ρ w u) (mixed ρ w u) + (w * blend ρ)^2 =
      w^2 + 2*w*dot ρ u + dot u u := by
  have h : dot (mixed ρ w u) (mixed ρ w u) =
      w^2 * dot ρ ρ + 2*w*dot ρ u + dot u u := by
    simp only [dot,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold mixed; ring
  rw [h,mul_pow,blend,Real.sq_sqrt (sub_nonneg.mpr hρ)]
  ring

lemma blend_variance (ρ : Vec r) (hρ : dot ρ ρ ≤ 1) :
    dot ρ ρ + (blend ρ)^2 = 1 := by
  rw [blend,Real.sq_sqrt (sub_nonneg.mpr hρ)]
  ring

abbrev space (N : Factor D) (M : Market D) := N.S.Ω × M.S.Ω
abbrev law (N : Factor D) (M : Market D) := N.S.P.prod M.S.P
abbrev field (N : Factor D) (M : Market D) (s : ℝ) := (N.S.F s).prod (M.S.F s)
def point (N : Factor D) (M : Market D) (t : ℝ) (p : space N M) : State d r :=
  (N.Y t p.1,N.B t p.1,M.W t p.2)

lemma point_joint (N : Factor D) (M : Market D) :
    Measurable (fun p : ℝ × space N M => point N M p.1 p.2) :=
  (N.equation.paths.joint.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    ((N.noise.1.joint.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      (M.noise.1.joint.comp (measurable_fst.prodMk measurable_snd.snd)))

lemma point_adapted (N : Factor D) (M : Market D) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    Measurable[field N M t] (point N M s) := by
  have h := show s ∈ Icc 0 D.T from ⟨hs,hst.trans ht⟩
  have hf := @measurable_fst N.S.Ω M.S.Ω (N.S.F t) (M.S.F t)
  have hg := @measurable_snd N.S.Ω M.S.Ω (N.S.F t) (M.S.F t)
  exact (((N.equation.paths.adapted _ h).mono (N.S.F.mono hst) le_rfl).comp hf).prodMk
    ((((N.noise.1.adapted _ h).mono (N.S.F.mono hst) le_rfl).comp hf).prodMk
      (((M.noise.1.adapted _ h).mono (M.S.F.mono hst) le_rfl).comp hg))

lemma point_ae (N : Factor D) (M : Market D) :
    ∀ᵐ p ∂law N M, ContinuousOn (fun t => point N M t p) (Icc 0 D.T) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae N.equation.paths.paths,
    Measure.quasiMeasurePreserving_fst.ae N.noise.1.paths,
    Measure.quasiMeasurePreserving_snd.ae M.noise.1.paths] with p hy hb hw
  exact hy.prodMk (hb.prodMk hw)

lemma scaled_fresh {S : Basis} {W : Proc S ℝ} {T s t : ℝ} (c : ℝ)
    (hw : IsBrownian S T W) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Fresh S.P (S.F s) (fun ω => c * (W t ω - W s ω))
      (gaussianReal 0 (((t-s)*c^2).toNNReal)) := by
  have h := brownian_fresh hw hs hst ht
  have he : (gaussianReal 0 (t-s).toNNReal).map (c * ·) =
      gaussianReal 0 (((t-s)*c^2).toNNReal) := by
    rw [gaussianReal_map_const_mul,mul_zero]
    congr 1
    ext
    rw [NNReal.coe_mul,Real.coe_toNNReal _ (sub_nonneg.mpr hst),
      Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.mpr hst) (sq_nonneg c))]
    exact mul_comm _ _
  rw [← he]
  intro E hE A hA
  have hm : Measurable (c * ·) := measurable_const.mul measurable_id
  rw [Measure.map_apply hm hA]
  exact h E hE ((fun x => c*x) ⁻¹' A) (hm hA)

theorem point_fresh (N : Factor D) (M : Market D) (u : Vec r) (c : ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    Fresh (law N M) (field N M s)
      (fun p => linear u c (point N M t p) - linear u c (point N M s p))
      (gaussianReal 0 (((t-s)*(dot u u+c^2)).toNNReal)) := by
  let X := fun ω => dot u (N.B t ω) - dot u (N.B s ω)
  have hx (t : ℝ) : Measurable (fun ω => dot u (N.B t ω)) := by
    have hm := N.noise.1.joint.comp (measurable_const (a:=t) |>.prodMk measurable_id)
    unfold dot
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul ((measurable_pi_apply i).comp hm)
  have hX : Fresh N.S.P (N.S.F s) X (gaussianReal 0 (((t-s)*dot u u).toNNReal)) :=
    (N.noise.2 u).2 s t hs hst ht
  have hy (t : ℝ) : Measurable (M.W t) :=
    M.noise.1.joint.comp (measurable_const.prodMk measurable_id)
  have hp := hX.prod_add (scaled_fresh c M.noise hs hst ht)
    (N.S.F.le _) (M.S.F.le _) ((hx t).sub (hx s))
    (measurable_const.mul ((hy t).sub (hy s)))
  rw [gaussianReal_conv_gaussianReal,add_zero,←Real.toNNReal_add
    (mul_nonneg (sub_nonneg.mpr hst) (diagonal u))
    (mul_nonneg (sub_nonneg.mpr hst) (sq_nonneg c)),←mul_add] at hp
  convert hp using 1
  ext p
  unfold linear point X
  ring

end Input
end LSV.RateControl
