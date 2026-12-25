module

public import LSV.MainTheorem
public import Lane_Identification.FullPathSemantics

@[expose] public section

/-!
# Theorem 1.1 from the usual local integral input equations

The lifted scalar and vector formulations have no integrability-in-mean
requirement. On the finite horizon all driver and coefficient readouts
and both equations are simultaneously valid outside one exceptional set.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal

namespace LSV.Identification

lemma lifted_integral_all {S : Basis} {T : ℝ} {J : Proc S ℝ}
    {J' : ℝ≥0 → Expanded S → ℝ} (h : Lifted T J J') :
    ∀ᵐ p ∂productP S, ∀ u : ℝ≥0, (u:ℝ) ≤ T →
      (∫ s in Ioc 0 u, J' s p ∂nnvolume) = ∫ s, J s p.1 ∂dt u := by
  filter_upwards [h] with p hp u hu
  have he : (fun s : ℝ≥0 => J' s p) = fun s : ℝ≥0 =>
      ((Iic T).indicator (fun s => J s p.1)) (s:ℝ) := funext hp
  rw [he,time_integral ((Iic T).indicator (fun s => J s p.1)) u,
    integral_indicator measurableSet_Iic,dt,Measure.restrict_restrict measurableSet_Iic,
    inter_comm,Ioc_inter_Iic,inf_eq_left.mpr hu]

variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}

/-- LSV equation and its prescribed factor equation on a common full
event, including the terminal time. The auxiliary coordinate supplies no
Brownian increment on [0,T]. -/
def JointIntegralIdentity (C : Coupling M N) : Prop :=
  ∃ (H : ℝ≥0 → Expanded C.S → ℝ) (Z : Fin d → Fin r → ℝ≥0 → Expanded C.S → ℝ),
    LocallyBrownianIntegrable (productF C.S D.T) (productP C.S) H ∧
    (∀ i j, LocallyBrownianIntegrable (productF C.S D.T) (productP C.S) (Z i j)) ∧
    ∀ᵐ p ∂productP C.S, ∀ t : ℝ≥0, (t:ℝ) ≤ D.T →
      driver D.T C.W t p = C.W t p.1 ∧
      (∀ j, driver D.T (fun s ω => C.B s ω j) t p = C.B t p.1 j) ∧
      H t p = A D C.R t (C.X t p.1) (C.Y t p.1) ∧
      (∀ i j, Z i j t p = D.beta (t,C.Y t p.1) i j) ∧
      C.X t p.1 = D.x₀ -
        (∫ s, (A D C.R s (C.X s p.1) (C.Y s p.1))^2 ∂dt t)/2 +
        (driver_brownian D.hT.le C.noise.1).localItoIntegral H t p ∧
      ∀ i, C.Y t p.1 i = D.y₀ i +
        (∫ s, D.b (s,C.Y s p.1) i ∂dt t) +
        vectorIntegral D.hT.le C.noise.2.1 (Z i) t p

theorem coupling_joint_ito (C : Coupling M N) : JointIntegralIdentity C := by
  obtain ⟨⟨X',A',H,hx,hX,hA,hH⟩,_,V,_,hv,hi⟩ := coupling_ito C
  refine ⟨H,factorIntegrand D V,hx.locallyBrownianIntegrable_diff,
    fun i => (hi i).2.1,?_⟩
  have hb := ae_all_iff.mpr (fun i => lifted_integral_all (factorDrift_lifted hv i))
  have hβ := ae_all_iff.mpr (fun i => ae_all_iff.mpr (factor_lifted hv i))
  have he : ∀ᵐ p ∂productP C.S, ∀ i t, V t p i = D.y₀ i +
      (∫ s in Ioc 0 t, factorDrift D V i s p ∂nnvolume) +
      vectorIntegral D.hT.le C.noise.2.1 (factorIntegrand D V i) t p :=
    ae_all_iff.mpr (fun i => (hi i).2.2)
  filter_upwards [hX,hH,hv,lifted_integral_all hA,hx.eq_indist,hb,hβ,he,
    Measure.quasiMeasurePreserving_fst.ae C.price.paths.starts]
    with p hX' hH' hv' hA' hx' hb' hβ' he' hstart t ht
  refine ⟨driver_on C.W ht p,fun j => driver_on (fun u ω => C.B u ω j) ht p,
    (hH' t).trans (ite_eq_left ht),fun i j => (hβ' i j t).trans (ite_eq_left ht),?_,?_⟩
  · have h := hx' t
    rw [hX' t,hX' 0,hA' t ht] at h
    simp only [freeze,clamp,min_eq_left ht,NNReal.coe_zero,min_eq_left D.hT.le,
      hstart,integral_div,integral_neg,neg_div,sub_eq_add_neg] at h ⊢
    exact h
  · intro i
    have h := he' i t
    rw [hv' t,hb' i t ht] at h
    simpa only [freeze,clamp,min_eq_left ht] using h

/-- Inputs are prescribed paths satisfying the usual finite-horizon
integral equations. There is no lag-sum convergence postulate here. -/
theorem usual_weak_existence {S₁ S₂ : Basis}
    {X W : Proc S₁ ℝ} {Y : Proc S₂ (Vec d)} {B : Proc S₂ (Vec r)}
    (hw : IsBrownian S₁ D.T W) (hb : IsBrownianVec S₂ D.T B)
    (hx : Paths S₁ D.T X D.x₀)
    (hxe : LiftIto S₁ D.T X W (fun s ω => -(D.c (s,X s ω))^2/2)
      (fun s ω => D.c (s,X s ω))) (hye : FactorIto D Y hb) :
    let M : Market D := ⟨S₁,X,W,hw,
      (scalar_iff_ito D.hT.le hw hx D.cm).mpr ⟨hx,hxe⟩⟩
    let N : Factor D := ⟨S₂,Y,B,hb,(factor_iff_ito hb).mpr hye⟩
    A1 M N → A2 M N →
    ∃ C : Coupling M N, JointIntegralIdentity C := by
  intro M N h₁ h₂
  obtain ⟨C⟩ := theorem1_1 d r D M N h₁ h₂
  exact ⟨C,coupling_joint_ito C⟩

end LSV.Identification
