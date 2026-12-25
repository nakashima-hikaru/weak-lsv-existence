module

public import Lane_Identification.FiniteIto

@[expose] public section

/-!
# Vector-factor semantics on the given finite-horizon filtration

The paper's factor equation is a sum of scalar local Itô integrals, including
when the integrands are not integrable in expectation. The auxiliary
Wiener tail used to invoke the half-line library is irrelevant on the
whole horizon: each driver agrees there pointwise with its original
coordinate. No joint independence of continuations after T is asserted.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal

namespace LSV.Identification

lemma tendsto_add_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : ℕ → Ω → ℝ} {u v : Ω → ℝ}
    (hf : TendstoInMeasure P f atTop u) (hg : TendstoInMeasure P g atTop v) :
    TendstoInMeasure P (fun n ω => f n ω + g n ω) atTop (fun ω => u ω + v ω) := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  have ha := hf (ε/2) (half_pos hε)
  have hb := hg (ε/2) (half_pos hε)
  have hab := ha.add hb
  rw [zero_add] at hab
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hab (fun _ => bot_le)
  intro n
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [mem_union,mem_ofPred_eq] at hω ⊢
  by_contra! h
  rw [add_sub_add_comm] at hω
  exact (not_lt.mpr hω) ((norm_add_le _ _).trans_lt (by linarith [h.1,h.2]))

lemma tendsto_finsum_prob {Ω J : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f : J → ℕ → Ω → ℝ) (u : J → Ω → ℝ)
    (hf : ∀ j, TendstoInMeasure P (f j) atTop (u j)) (s : Finset J) :
    TendstoInMeasure P (fun n ω => ∑ j ∈ s, f j n ω) atTop (fun ω => ∑ j ∈ s, u j ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    simp [not_le.mpr hε]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact tendsto_add_prob (hf a) ih

variable {S : Basis} {T : ℝ} {d r : ℕ}
    {B : Proc S (Vec r)} {D : Data d r} {Y : Proc S (Vec d)}

theorem brownian_component (hB : IsBrownianVec S T B) (j : Fin r) :
    IsBrownian S T (fun t ω => B t ω j) := by
  refine ⟨⟨(measurable_pi_apply j).comp hB.1.joint,
    fun t ht => (measurable_pi_apply j).comp (hB.1.adapted t ht),?_,?_⟩,?_⟩
  · filter_upwards [hB.1.starts] with ω hω
    rw [hω]
    rfl
  · filter_upwards [hB.1.paths] with ω hω
    exact (continuous_apply j).comp_continuousOn hω
  have he (v : Vec r) : dot (Pi.single j 1) v = v j := by
    simp [dot, Pi.single_apply]
  simpa only [he,Pi.single_eq_same] using hB.2 (Pi.single j 1)

/-- Sum of scalar local Itô integrals against a Brownian vector. Each
term is an imported local integral for the full product filtration. -/
def vectorIntegral (hT : 0 ≤ T) (hB : IsBrownianVec S T B)
    (Z : Fin r → ℝ≥0 → Expanded S → ℝ) (t : ℝ≥0) (p : Expanded S) : ℝ :=
  ∑ j, (driver_brownian hT (brownian_component hB j)).localItoIntegral (Z j) t p

theorem vector_lag_iff_local (hT : 0 ≤ T) (hB : IsBrownianVec S T B)
    {t : ℝ≥0} (ht : (t:ℝ) ≤ T)
    {J : Fin r → Proc S ℝ} {Z : Fin r → ℝ≥0 → Expanded S → ℝ}
    (hz : ∀ j, LocallyBrownianIntegrable (productF S T) (productP S) (Z j))
    (he : ∀ j, Lifted T (J j) (Z j)) (u : S.Ω → ℝ) :
    TendstoInMeasure S.P
      (fun n ω => ∑ j, itoSum (fun s => J j s ω) (fun s => B s ω j) t n) atTop u ↔
      vectorIntegral hT hB Z t =ᵐ[productP S] (fun p => u p.1) := by
  have hc (j : Fin r) : TendstoInMeasure (productP S)
      (fun n p => itoSum (fun s => J j s p.1) (fun s => B s p.1 j) t n) atTop
      ((driver_brownian hT (brownian_component hB j)).localItoIntegral (Z j) t) := by
    have h := brownian_component hB j
    exact TendstoInMeasure.congr_left
      (nnSum_agrees ht (lifted_on (he j)) (fun t ω => B t ω j))
      (nnSum_local (driver_brownian hT h) (driver_cont hT h) (hz j) t)
  have hr := tendsto_finsum_prob _ _ hc Finset.univ
  rw [← project_tendsto]
  exact ⟨tendstoInMeasure_ae_unique hr,fun h => TendstoInMeasure.congr_right h hr⟩

def factorIntegrand (D : Data d r) (V : ℝ≥0 → Expanded S → Vec d)
    (i : Fin d) (j : Fin r) : ℝ≥0 → Expanded S → ℝ :=
  takeRate D.T (fun z => D.beta z i j) V

/-- The traditional sum-of-local-integrals formulation of the paper's
factor equation. Drift and diffusion have only pathwise integrability.
No Brownian martingale representation property is needed. -/
def LocalFactorEquation (D : Data d r) (Y : Proc S (Vec d))
    (hB : IsBrownianVec S D.T B) : Prop :=
  Paths S D.T Y D.y₀ ∧
  (∀ᵐ ω ∂S.P, ∀ i, Integrable (fun s => D.b (s, Y s ω) i) (dt D.T)) ∧
  ∃ V : ℝ≥0 → Expanded S → Vec d,
    IsStronglyPredictable (productF S D.T) V ∧
    V ≡ᵐ[productP S] freeze D.T Y ∧
    (∀ i j, LocallyBrownianIntegrable (productF S D.T) (productP S)
      (factorIntegrand D V i j)) ∧
    ∀ t : ℝ≥0, (t:ℝ) ≤ D.T → ∀ i,
      vectorIntegral D.hT.le hB (factorIntegrand D V i) t =ᵐ[productP S]
        (fun p => Y t p.1 i - D.y₀ i - ∫ s, D.b (s, Y s p.1) i ∂dt t)

lemma factor_lifted {V : ℝ≥0 → Expanded S → Vec d}
    (hv : V ≡ᵐ[productP S] freeze D.T Y) (i : Fin d) (j : Fin r) :
    Lifted D.T (S:=S) (fun s ω => D.beta (s,Y s ω) i j) (factorIntegrand D V i j) :=
  takeRate_lifted hv (fun z => D.beta z i j)

/-- Simultaneous equivalence on every finite horizon, in both directions. -/
theorem factor_iff_local (hB : IsBrownianVec S D.T B) :
    FactorEquation D S Y B ↔ LocalFactorEquation D Y hB := by
  constructor
  · intro h
    obtain ⟨V,hp,_,hv⟩ := predictable_copy D.hT.le h.paths
    have hi (i : Fin d) (j : Fin r) :
        LocallyBrownianIntegrable (productF S D.T) (productP S) (factorIntegrand D V i j) := by
      exact lifted_local
        (takeRate_predictable ((measurable_pi_apply j).comp
          ((measurable_pi_apply i).comp D.betam)) hp)
        (factor_lifted hv i j) (h.diffusion.mono fun _ hω => hω i j)
    refine ⟨h.paths,h.drift,V,hp,hv,hi,?_⟩
    intro t ht i
    exact (vector_lag_iff_local D.hT.le hB (t:=t) ht (hi i) (factor_lifted hv i) _).mp
      (h.equation t ⟨t.coe_nonneg,ht⟩ i)
  · rintro ⟨hy,hb,V,_,hv,hi,he⟩
    refine ⟨hy,hb,?_,?_⟩
    · apply ae_all_iff.mpr
      intro i
      apply ae_all_iff.mpr
      intro j
      apply lifted_integrable_back D.hT.le (lifted_square (factor_lifted hv i j))
      filter_upwards [(hi i j).ae_memLp] with p hp u
      have h := hp u
      rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] at h
      exact h.integrable_sq
    intro t ht i
    obtain ⟨u,rfl⟩ := NNReal.range_coe.ge (show t ∈ Ici (0:ℝ) from ht.1)
    exact (vector_lag_iff_local D.hT.le hB (t:=u) ht.2 (hi i) (factor_lifted hv i) _).mpr
      (he u ht.2 i)

end LSV.Identification
