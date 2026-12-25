module

public import Lane_Identification.TimeEnergy

@[expose] public section

/-!
# §8. Two approximations with the same time partition

A Borel state coefficient is approximated in the time-probability norm,
not by its values at mesh points. Continuous approximants can be sampled
at left endpoints. The SDE convention in the statement instead uses the
preceding-interval means of the original coefficient. Both errors vanish.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open scoped ENNReal BoundedContinuousFunction

namespace LSV.Identification

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {t T : ℝ} {f : Ω → ℝ → ℝ}

lemma delay_memLp (ht : 0 < t) (hm : Measurable (Function.uncurry f))
    (hi : MemLp (Function.uncurry f) 2 (clock P t)) (n : ℕ) :
    MemLp (Function.uncurry (delay f t n)) 2 (clock P t) :=
  grid_memLp (X := history f (Lag.mesh t n)) (Lag.mesh_pos ht n).le (last_node t n)
    (fun k _ => history_meas hm _ k)
    (fun _ hk => history_memLp hm hi (Lag.mesh_pos ht n) (last_node t n).le hk)

theorem delay_cost (ht : 0 < t) (hm : Measurable (Function.uncurry f))
    (hi : MemLp (Function.uncurry f) 2 (clock P t)) :
    Tendsto (fun n => cost P t (delay f t n) f) atTop (𝓝 0) := by
  let b : Ω → ℝ := fun ω => 4 * ∫ r in Ioc 0 t, f ω r ^ 2
  have hb : Integrable b P := hi.integrable_sq.integral_prod_left.const_mul 4
  let e := fun n ω => ∫ r in Ioc 0 t, (delay f t n ω r - f ω r)^2
  have he (n : ℕ) : Integrable (e n) P :=
    ((delay_memLp ht hm hi n).sub hi).integrable_sq.integral_prod_left
  suffices hh : Tendsto (fun n => ∫ ω, e n ω ∂P) atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂P)) by
    rw [integral_zero] at hh
    exact hh
  apply tendsto_integral_of_dominated_convergence b (fun n => (he n).aestronglyMeasurable) hb
  · intro n
    filter_upwards [path_memLp hm hi] with ω hω
    have h1 : IntegrableOn (f ω) (Lag.span (Lag.mesh t n) (2^n)) := by
      rw [Lag.domain]; exact hω.integrable (by norm_num)
    have h2 : IntegrableOn (fun r => (f ω r)^2) (Lag.span (Lag.mesh t n) (2^n)) := by
      rw [Lag.domain]; exact hω.integrable_sq
    have hc := Lag.contract_two (Lag.mesh_pos ht n) h1 h2
    rw [Lag.domain] at hc
    have h3 := rough_triangle (Lag.lag_memLp ht (f ω) n)
      (memLp_const (0:ℝ)) hω
    simp only [sub_zero,zero_sub,neg_sq] at h3
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ e n ω from
      integral_nonneg fun _ => sq_nonneg _)]
    unfold e delay b Lag.lag
    unfold Lag.lag at h3
    exact h3.trans (by linarith)
  · filter_upwards [path_memLp hm hi] with ω hω
    exact Lag.lag_L2 ht hω

variable {S : Basis} {E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {X : Proc S E} {x : E}

def left (X : Proc S E) (g : ℝ × E → ℝ) (δ : ℝ) (k : ℕ) (ω : S.Ω) : ℝ :=
  observed X g ω (node δ k)

def sampled (X : Proc S E) (g : ℝ × E → ℝ) (t : ℝ) (n : ℕ) (ω : S.Ω) (r : ℝ) :=
  grid (Lag.mesh t n) (2^n) (left X g (Lag.mesh t n)) ω r

omit [BorelSpace E] [SecondCountableTopology E] in
lemma left_meas (hx : Paths S T X x) {g : ℝ × E → ℝ} (hg : Measurable g)
    (δ : ℝ) (k : ℕ) : Measurable (left X g δ k) :=
  (observed_meas hx hg).comp (measurable_id.prodMk measurable_const)

omit [BorelSpace E] [SecondCountableTopology E] in
lemma left_knownAt (hx : Paths S T X x) {g : ℝ × E → ℝ} (hg : Measurable g)
    {δ : ℝ} (hδ : 0 ≤ δ) {N k : ℕ} (hk : k < N) (hT : node δ N ≤ T) :
    KnownAt S (node δ k) (left X g δ k) :=
  ⟨left X g δ k, hg.comp (measurable_const.prodMk (left_known hx hδ hk hT)),
    Filter.EventuallyEq.rfl⟩

lemma left_memLp (hx : Paths S T X x) (g : ℝ × E →ᵇ ℝ) (δ : ℝ) (k : ℕ) :
    MemLp (left X g δ k) 2 S.P :=
  MemLp.of_bound (left_meas hx g.continuous.measurable δ k).aestronglyMeasurable ‖g‖
    (Eventually.of_forall fun _ => g.norm_coe_le_norm _)

lemma sampled_memLp (ht : 0 < t) (hx : Paths S T X x) (g : ℝ × E →ᵇ ℝ) (n : ℕ) :
    MemLp (Function.uncurry (sampled X g t n)) 2 (clock S.P t) :=
  grid_memLp (X := left X g (Lag.mesh t n)) (Lag.mesh_pos ht n).le (last_node t n)
    (fun k _ => left_meas hx g.continuous.measurable _ k)
    (fun k _ => left_memLp hx g _ k)

lemma observed_memLp (hx : Paths S T X x) (g : ℝ × E →ᵇ ℝ) (t : ℝ) :
    MemLp (Function.uncurry (observed X g)) 2 (clock S.P t) :=
  MemLp.of_bound (observed_meas hx g.continuous.measurable).aestronglyMeasurable ‖g‖
    (Eventually.of_forall fun _ => g.norm_coe_le_norm _)

theorem sampled_cost (ht : 0 < t) (htT : t ≤ T) (hx : Paths S T X x) (g : ℝ × E →ᵇ ℝ) :
    Tendsto (fun n => cost S.P t (sampled X g t n) (observed X g)) atTop (𝓝 0) := by
  let F := fun n (p : S.Ω × ℝ) => (sampled X g t n p.1 p.2 - observed X g p.1 p.2)^2
  have hi (n : ℕ) : Integrable (F n) (clock S.P t) :=
    ((sampled_memLp ht hx g n).sub (observed_memLp hx g t)).integrable_sq
  have htime : ∀ᵐ p ∂clock S.P t, p.2 ∈ Ioc 0 t :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  have hpath : ∀ᵐ p ∂clock S.P t, ContinuousOn (fun r => X r p.1) (Icc 0 T) :=
    Measure.quasiMeasurePreserving_fst.ae hx.paths
  have hbd (n : ℕ) : ∀ᵐ p ∂clock S.P t, ‖F n p‖ ≤ (2*‖g‖)^2 := by
    filter_upwards [htime] with p hp
    obtain ⟨k,hk,hp'⟩ := Lag.cover (Lag.mesh_pos ht n).le (2^n)
      (x := p.2) (by rwa [Lag.domain])
    unfold F sampled grid
    rw [stair_eq (Lag.mesh_pos ht n).le hk hp', norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _))
  have hcv : ∀ᵐ p ∂clock S.P t, Tendsto (fun n => F n p) atTop (𝓝 0) := by
    filter_upwards [hpath,htime] with p hp hr
    have hc : ContinuousOn (observed X g p.1) (Icc 0 t) :=
      g.continuous.comp_continuousOn
        (continuousOn_id.prodMk (hp.mono (Icc_subset_Icc_right htT)))
    have hh := ((stair_limit ht hr hc).sub
      (tendsto_const_nhds (x := observed X g p.1 p.2))).pow 2
    rw [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)] at hh
    exact hh
  simp_rw [fun n => cost_prod (sampled_memLp ht hx g n) (observed_memLp hx g t)]
  have hh := tendsto_integral_of_dominated_convergence (μ := clock S.P t) (F := F)
    (f := fun _ => 0) (fun _ => (2*‖g‖)^2) (fun n => (hi n).aestronglyMeasurable)
    (integrable_const _) hbd hcv
  rw [integral_zero] at hh
  exact hh

/-- Continuous approximation is with respect to the actual state-time law.
No regularity is required of the Borel coefficient itself. -/
theorem exists_continuous_approx (hx : Paths S T X x) {g : ℝ × E → ℝ}
    (hg : Measurable g)
    (hi : MemLp (Function.uncurry (observed X g)) 2 (clock S.P t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℝ × E →ᵇ ℝ, cost S.P t (observed X g) (observed X q) ≤ ε := by
  let obs := fun p : S.Ω × ℝ => (p.2,X p.2 p.1)
  have hm : Measurable obs := measurable_snd.prodMk (hx.joint.comp measurable_swap)
  have hh : MemLp g 2 ((clock S.P t).map obs) :=
    (memLp_map_measure_iff hg.aestronglyMeasurable hm.aemeasurable).mpr hi
  have ht2 : ENNReal.ofReal (2:ℝ) = 2 := by
    rw [← one_add_one_eq_two,ENNReal.ofReal_add zero_le_one zero_le_one]
    norm_num
  rw [← ht2] at hh
  obtain ⟨q,hq,_⟩ := MemLp.exists_boundedContinuous_integral_rpow_sub_le
    (by norm_num : (0:ℝ) < 2) hh hε
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs] at hq
  have hq' : Measurable (fun z => (g z - q z)^2) :=
    (hg.sub q.continuous.measurable).pow_const 2
  rw [integral_map hm.aemeasurable hq'.aestronglyMeasurable] at hq
  refine ⟨q, ?_⟩
  rw [cost_prod hi (observed_memLp hx q t)]
  exact hq

end LSV.Identification
