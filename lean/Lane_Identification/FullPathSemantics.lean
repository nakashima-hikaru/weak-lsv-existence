module

public import Lane_Identification.VectorIntegral
public import Lane_Identification.Assembly

@[expose] public section

/-!
# Full-path reading of the paper's finite-horizon equations

All identities below are identities of continuous processes up to
indistinguishability, not just separate assertions at individual times.
The statements here justify the meaning of the equations; they do not
supply any assumptions for the existence proof.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal

namespace LSV.Identification

variable {S : Basis} {T : ℝ} {d r : ℕ} {X W : Proc S ℝ} {x : ℝ}
    {B : Proc S (Vec r)} {D : Data d r} {Y : Proc S (Vec d)}

def factorDrift (D : Data d r) (V : ℝ≥0 → Expanded S → Vec d) (i : Fin d) :
    ℝ≥0 → Expanded S → ℝ :=
  takeRate D.T (fun z => D.b z i) V

def FactorIto (D : Data d r) (Y : Proc S (Vec d))
    (hB : IsBrownianVec S D.T B) : Prop :=
  Paths S D.T Y D.y₀ ∧
  ∃ V : ℝ≥0 → Expanded S → Vec d,
    IsStronglyPredictable (productF S D.T) V ∧
    V ≡ᵐ[productP S] freeze D.T Y ∧
    ∀ i, (∀ᵐ p ∂productP S, ∀ u : ℝ≥0,
      IntegrableOn (fun s => factorDrift D V i s p) (Ioc 0 u) nnvolume) ∧
    (∀ j, LocallyBrownianIntegrable (productF S D.T) (productP S)
      (factorIntegrand D V i j)) ∧
    (fun t p => V t p i) ≡ᵐ[productP S] (fun t p => D.y₀ i +
      (∫ s in Ioc 0 t, factorDrift D V i s p ∂nnvolume) +
      vectorIntegral D.hT.le hB (factorIntegrand D V i) t p)

lemma factorDrift_lifted {V : ℝ≥0 → Expanded S → Vec d}
    (hv : V ≡ᵐ[productP S] freeze D.T Y) (i : Fin d) :
    Lifted D.T (S:=S) (fun s ω => D.b (s,Y s ω) i) (factorDrift D V i) :=
  takeRate_lifted hv (fun z => D.b z i)

lemma vector_continuous (hT : 0 ≤ T) (hB : IsBrownianVec S T B)
    {Z : Fin r → ℝ≥0 → Expanded S → ℝ}
    (hz : ∀ j, LocallyBrownianIntegrable (productF S T) (productP S) (Z j)) :
    ∀ᵐ p ∂productP S, Continuous (fun t => vectorIntegral hT hB Z t p) := by
  have h := ae_all_iff.mpr (fun j =>
    (driver_brownian hT (brownian_component hB j)).ae_continuous_localItoIntegral
      (driver_cont hT (brownian_component hB j)) (hz j))
  filter_upwards [h] with p hp
  exact continuous_finsetSum _ fun j _ => hp j

lemma vector_flat (hT : 0 ≤ T) (hB : IsBrownianVec S T B)
    {J : Fin r → Proc S ℝ} {Z : Fin r → ℝ≥0 → Expanded S → ℝ}
    (hz : ∀ j, LocallyBrownianIntegrable (productF S T) (productP S) (Z j))
    (he : ∀ j, Lifted T (J j) (Z j)) (t : ℝ≥0) :
    vectorIntegral hT hB Z t =ᵐ[productP S] vectorIntegral hT hB Z (min t T.toNNReal) := by
  filter_upwards [ae_all_iff.mpr
    (fun j => local_flat hT (brownian_component hB j) (hz j) (he j) t)] with p hp
  exact Finset.sum_congr rfl fun j _ => hp j

/-- Fixed-time lagged-sum convergence implies, and is implied by, the
usual continuous-path integral equation driven by the original vector. -/
theorem factor_iff_ito (hB : IsBrownianVec S D.T B) :
    FactorEquation D S Y B ↔ FactorIto D Y hB := by
  rw [factor_iff_local hB]
  constructor
  · rintro ⟨hy,hd,V,hp,hv,hi,he⟩
    refine ⟨hy,V,hp,hv,fun i => ?_⟩
    have hl := factorDrift_lifted hv i
    have ha := lifted_integrable hl (hd.mono fun _ hw => hw i)
    refine ⟨ha,hi i,(indist_iff_forall_ae_eq ?_ ?_).mpr ?_⟩
    · filter_upwards [freeze_cont D.hT.le hy,hv] with p hc h
      simp only [h]
      exact (continuous_apply i).comp hc
    · filter_upwards [ha,vector_continuous D.hT.le hB (hi i)] with p h1 h2
      exact (continuous_const.add (continuous_integral_Ioc_of_forall_integrable h1)).add h2
    intro t
    let u := min t D.T.toNNReal
    have hu : (u:ℝ) = clamp D.T t := by simp [u,clamp,Real.coe_toNNReal _ D.hT.le]
    have huT : (u:ℝ) ≤ D.T := hu ▸ (clamp_mem D.hT.le t).2
    filter_upwards [he u huT i,hv,lifted_integral hl t,
      vector_flat D.hT.le hB (hi i) (factor_lifted hv i) t] with p h1 h2 h3 h4
    change vectorIntegral D.hT.le hB (factorIntegrand D V i) u p =
      Y u p.1 i - D.y₀ i - ∫ s, D.b (s,Y s p.1) i ∂dt u at h1
    rw [hu] at h1
    rw [h2 t, h3, h4, h1]
    unfold freeze
    ring
  · rintro ⟨hy,V,hp,hv,hi⟩
    refine ⟨hy,ae_all_iff.mpr (fun i =>
      lifted_integrable_back D.hT.le (factorDrift_lifted hv i) (hi i).1),
      V,hp,hv,fun i => (hi i).2.1,?_⟩
    intro t ht i
    filter_upwards [(hi i).2.2,hv,lifted_integral (factorDrift_lifted hv i) t] with p h1 h2 h3
    have he := h1 t
    rw [h2 t,h3] at he
    simp only [freeze,clamp,min_eq_left ht] at he
    linarith

theorem scalar_iff_ito {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] {Z : Proc S E} {z : E} {g : ℝ × E → ℝ}
    (hT : 0 ≤ T) (hw : IsBrownian S T W) (hz : Paths S T Z z)
    (hg : Measurable g) :
    ScalarEquation S T x X W (fun t ω => g (t,Z t ω)) ↔
      Paths S T X x ∧ LiftIto S T X W (fun t ω => -(g (t,Z t ω))^2/2)
        (fun t ω => g (t,Z t ω)) :=
  ⟨fun h => ⟨h.paths,(finite_of_scalar h).half hT hw h.paths hz
    (a := fun p => -(g p)^2/2) ((hg.pow_const 2).neg.div_const 2) hg⟩,
   fun h => scalar_of_finite h.1 (h.2.toFinite hT hw)⟩

/-- The two SDEs of a coupling, with the original drivers and the
factor equation on the very same price/driver filtration. -/
theorem coupling_ito {M : Market D} {N : Factor D} (C : Coupling M N) :
    LiftIto C.S D.T C.X C.W
      (fun t ω => -(A D C.R t (C.X t ω) (C.Y t ω))^2/2)
      (fun t ω => A D C.R t (C.X t ω) (C.Y t ω)) ∧
    FactorIto D C.Y C.noise.2.1 :=
  ⟨((scalar_iff_ito D.hT.le C.noise.1 (state_paths C.price.paths C.factor.paths)
      C.diffusionBorel).mp C.price).2,
    (factor_iff_ito C.noise.2.1).mp C.factor⟩

end LSV.Identification
