module

public import Lane_Identification.SquareTest

@[expose] public section

/-!
# §8. Passing from dyadic terminal times to arbitrary terminal times

This uses convergence of the *fixed* finite-coordinate test first.
The test cost is integrated under the true time-probability law. Values of
the Borel coefficient at isolated mesh times are not used.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open scoped ENNReal BoundedContinuousFunction

namespace LSV.Identification

variable {S : Basis} {T t K : ℝ} {t' : ℕ → ℝ} {n k : ℕ}
  {E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {X : Proc S E} {x : E}
  {W M : Proc S ℝ} {g : ℝ × E → ℝ}

lemma node_mem (ht : t ∈ Icc 0 T) (hk : k ≤ 2^n) :
    node (Lag.mesh t n) k ∈ Icc 0 T := by
  have h : 0 ≤ Lag.mesh t n := by have := ht.1; unfold Lag.mesh; positivity
  exact ⟨node_nonneg h _, (node_mono h hk).trans ((last_node t n).le.trans ht.2)⟩

lemma node_tendsto (hc : Tendsto t' atTop (𝓝 t)) (hp : ∀ i, t' i ∈ Icc 0 T)
    (hk : k ≤ 2^n) :
    Tendsto (fun i => node (Lag.mesh (t' i) n) k) atTop (𝓝[Icc 0 T] node (Lag.mesh t n) k) :=
  tendsto_nhdsWithin_iff.mpr ⟨(hc.div_const _).const_mul _,Eventually.of_forall fun i =>
    node_mem (hp i) hk⟩

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma node_eval_tendsto (ht : t ∈ Icc 0 T) (hc : Tendsto t' atTop (𝓝 t))
    (hp : ∀ i, t' i ∈ Icc 0 T) (hk : k ≤ 2^n) {f : ℝ → E} (hf : ContinuousOn f (Icc 0 T)) :
    Tendsto (fun i => f (node (Lag.mesh (t' i) n) k)) atTop (𝓝 (f (node (Lag.mesh t n) k))) :=
  (hf _ (node_mem ht hk)).tendsto.comp (node_tendsto hc hp hk)

omit [BorelSpace E] [SecondCountableTopology E] in
lemma sampleSum_converge (ht : t ∈ Icc 0 T) (hc : Tendsto t' atTop (𝓝 t))
    (hp : ∀ i, t' i ∈ Icc 0 T) (hx : Paths S T X x) (hW : IsBrownian S T W)
    (q : ℝ × E →ᵇ ℝ) (n : ℕ) :
    ∀ᵐ ω ∂S.P, Tendsto (fun i => sampleSum W X q (t' i) n ω) atTop
      (𝓝 (sampleSum W X q t n ω)) := by
  filter_upwards [hx.paths,hW.1.paths] with ω hω hw
  have hg : ContinuousOn (observed X q ω) (Icc 0 T) :=
    q.continuous.comp_continuousOn (continuousOn_id.prodMk hω)
  unfold sampleSum integralSum
  apply tendsto_finsetSum
  intro k hk
  have hkn := Finset.mem_range.mp hk
  exact (node_eval_tendsto ht hc hp hkn.le hg).mul
    ((node_eval_tendsto ht hc hp (Nat.succ_le_of_lt hkn) hw).sub
      (node_eval_tendsto ht hc hp hkn.le hw))

lemma cap_converge (ht : t ∈ Icc 0 T) (hc : Tendsto t' atTop (𝓝 t))
    (hp : ∀ i, t' i ∈ Icc 0 T) (hx : Paths S T X x) (hW : IsBrownian S T W)
    (hm : ∀ s ∈ Icc 0 T, Measurable (M s))
    (hm' : ∀ᵐ ω ∂S.P, ContinuousOn (fun r => M r ω) (Icc 0 T))
    (q : ℝ × E →ᵇ ℝ) (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (fun i => ∫ ω, min ((M (t' i) ω - sampleSum W X q (t' i) n ω)^2) B ∂S.P)
      atTop (𝓝 (∫ ω, min ((M t ω - sampleSum W X q t n ω)^2) B ∂S.P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => B) (fun i =>
    (cap_integrable ((hm _ (hp i)).sub (sampleSum_meas hW hx q _ n)) S.P B hB).1)
      (integrable_const _) (fun i => Eventually.of_forall fun ω => ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) hB)]
    exact min_le_right _ _
  filter_upwards [hm',sampleSum_converge ht hc hp hx hW q n] with ω hω hs
  have h := (hω t ht).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hc,Eventually.of_forall hp⟩)
  exact ((h.sub hs).pow 2).min tendsto_const_nhds

lemma clock_restrict (P : Measure S.Ω) [IsFiniteMeasure P] (ht : t ≤ T) :
    (clock P T).restrict (Set.univ ×ˢ Ioc 0 t) = clock P t := by
  unfold clock
  rw [← Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc_right ht)]

def paid (X : Proc S E) (g : ℝ × E → ℝ) (q : ℝ × E →ᵇ ℝ)
    (t : ℝ) (n : ℕ) (p : S.Ω × ℝ) : ℝ :=
  (Set.univ ×ˢ Ioc 0 t).indicator
    (fun p => (observed X g p.1 p.2 - sampled X q t n p.1 p.2)^2) p

lemma paid_integral (ht : 0 < t) (htT : t ≤ T)
    (hx : Paths S T X x) (hi : MemLp (Function.uncurry (observed X g)) 2 (clock S.P T))
    (q : ℝ × E →ᵇ ℝ) (n : ℕ) :
    (∫ p, paid X g q t n p ∂clock S.P T) =
      cost S.P t (observed X g) (sampled X q t n) := by
  have hi' := hi.mono_measure
    (Measure.prod_mono (le_refl S.P) (Measure.restrict_mono_set volume
      (show Ioc (0:ℝ) t ⊆ Ioc 0 T from Ioc_subset_Ioc_right htT)))
  unfold paid
  rw [integral_indicator (MeasurableSet.univ.prod measurableSet_Ioc),clock_restrict S.P htT,
    cost_prod hi' (sampled_memLp ht hx q n)]

lemma paid_meas (hx : Paths S T X x) (hg : Measurable g)
    (q : ℝ × E →ᵇ ℝ) (n : ℕ) (t : ℝ) : Measurable (paid X g q t n) := by
  have hs : Measurable (Function.uncurry (sampled X q t n)) :=
    stair_meas (a := left X q (Lag.mesh t n)) (fun k _ => left_meas hx q.continuous.measurable _ k) _
  exact (((observed_meas hx hg).sub hs).pow_const 2).indicator
    (MeasurableSet.univ.prod measurableSet_Ioc)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma paid_bound (X : Proc S E) (g : ℝ × E → ℝ) (q : ℝ × E →ᵇ ℝ) (n : ℕ)
    (ht : 0 < t) (p : S.Ω × ℝ) :
    ‖paid X g q t n p‖ ≤ 2 * (observed X g p.1 p.2)^2 + 2 * ‖q‖^2 := by
  unfold paid
  by_cases hp : p ∈ Set.univ ×ˢ Ioc 0 t
  · obtain ⟨k,hk,hr⟩ := Lag.cover (Lag.mesh_pos ht n).le (2^n) (x := p.2)
      (by rw [Lag.domain]; exact hp.2)
    rw [Set.indicator_of_mem hp]
    unfold sampled grid
    rw [stair_eq (Lag.mesh_pos ht n).le hk hr,Real.norm_eq_abs,abs_pow,sq_abs]
    have hq : ‖left X q (Lag.mesh t n) k p.1‖ ≤ ‖q‖ := q.norm_coe_le_norm _
    have hq2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
    rw [Real.norm_eq_abs,sq_abs] at hq2
    nlinarith [sq_nonneg (observed X g p.1 p.2 + left X q (Lag.mesh t n) k p.1)]
  · rw [Set.indicator_of_notMem hp,norm_zero]
    positivity

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma sampled_converge_at (ht : 0 < t) (htT : t ≤ T) (hc : Tendsto t' atTop (𝓝 t))
    (hp : ∀ i, t' i ∈ Ioc 0 T) (q : ℝ × E →ᵇ ℝ) (n : ℕ) (p : S.Ω × ℝ)
    (hX : ContinuousOn (fun r => X r p.1) (Icc 0 T))
    (hz : ∀ k : ℕ, p.2 ≠ node (Lag.mesh t n) k)
    (hr : p.2 ∈ Ioc 0 t) :
    Tendsto (fun i => sampled X q (t' i) n p.1 p.2) atTop
      (𝓝 (sampled X q t n p.1 p.2)) := by
  obtain ⟨k,hk,hr'⟩ := Lag.cover (Lag.mesh_pos ht n).le (2^n) (x := p.2)
    (by rwa [Lag.domain])
  have hlo : node (Lag.mesh t n) k < p.2 := hr'.1
  have hhi : p.2 < node (Lag.mesh t n) (k+1) :=
    lt_of_le_of_ne (by simpa [node,Nat.cast_succ] using hr'.2) (hz _)
  have hp' : ∀ i, t' i ∈ Icc 0 T := fun i => ⟨(hp i).1.le,(hp i).2⟩
  have hnode (j : ℕ) : Tendsto (fun i => node (Lag.mesh (t' i) n) j) atTop
      (𝓝 (node (Lag.mesh t n) j)) := (hc.div_const _).const_mul _
  have hs : ContinuousOn (observed X q p.1) (Icc 0 T) :=
    q.continuous.comp_continuousOn (continuousOn_id.prodMk hX)
  unfold sampled grid
  rw [stair_eq (Lag.mesh_pos ht n).le hk hr']
  apply (node_eval_tendsto ⟨ht.le,htT⟩ hc hp' hk.le hs).congr'
  filter_upwards [(hnode k).eventually (gt_mem_nhds hlo),
    (hnode (k+1)).eventually (lt_mem_nhds hhi)] with i hi hj
  have hcell : p.2 ∈ Lag.B (Lag.mesh (t' i) n) k := by
    refine ⟨hi, ?_⟩
    simpa only [node,Nat.cast_succ] using hj.le
  exact (stair_eq (Lag.mesh_pos (hp i).1 n).le hk hcell
    (fun k => left X q (Lag.mesh (t' i) n) k p.1)).symm

omit [BorelSpace E] [SecondCountableTopology E] in
lemma paid_converge (ht : 0 < t) (htT : t ≤ T) (hc : Tendsto t' atTop (𝓝 t))
    (hp : ∀ i, t' i ∈ Ioc 0 T) (hx : Paths S T X x) (q : ℝ × E →ᵇ ℝ) (n : ℕ) :
    ∀ᵐ p ∂clock S.P T, Tendsto (fun i => paid X g q (t' i) n p) atTop
      (𝓝 (paid X g q t n p)) := by
  have hpath : ∀ᵐ p ∂clock S.P T, ContinuousOn (fun r => X r p.1) (Icc 0 T) :=
    Measure.quasiMeasurePreserving_fst.ae hx.paths
  have htime : ∀ᵐ p ∂clock S.P T, p.2 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  have hz : ∀ᵐ p ∂clock S.P T, ∀ k : ℕ, p.2 ≠ node (Lag.mesh t n) k := by
    refine ae_all_iff.mpr fun k => ?_
    have hr : ∀ᵐ r ∂volume.restrict (Ioc 0 T), r ≠ node (Lag.mesh t n) k := by
      rw [ae_iff]
      simp
    exact Measure.quasiMeasurePreserving_snd.ae hr
  filter_upwards [hpath,htime,hz] with p hX hτ he
  have hne : p.2 ≠ t := by simpa only [last_node] using he (2^n)
  unfold paid
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have hr : p.2 ∈ Ioc 0 t := ⟨hτ.1,hlt.le⟩
    rw [Set.indicator_of_mem (show p ∈ Set.univ ×ˢ Ioc 0 t from ⟨mem_univ _,hr⟩)]
    apply ((tendsto_const_nhds (x := observed X g p.1 p.2)).sub
      (sampled_converge_at ht htT hc hp q n p hX he hr) |>.pow 2).congr'
    filter_upwards [hc.eventually (lt_mem_nhds hlt)] with i hi
    rw [Set.indicator_of_mem (show p ∈ Set.univ ×ˢ Ioc 0 (t' i) from
      ⟨mem_univ _,hτ.1,hi.le⟩)]
  · rw [Set.indicator_of_notMem (show p ∉ Set.univ ×ˢ Ioc 0 t from
      fun hp => hgt.not_ge hp.2.2)]
    apply tendsto_const_nhds.congr'
    filter_upwards [hc.eventually (gt_mem_nhds hgt)] with i hi
    exact (Set.indicator_of_notMem (show p ∉ Set.univ ×ˢ Ioc 0 (t' i) from
      fun hp => hi.not_ge hp.2.2) _).symm

theorem cost_converge (ht : 0 < t) (htT : t ≤ T) (hc : Tendsto t' atTop (𝓝 t))
    (hp : ∀ i, t' i ∈ Ioc 0 T) (hx : Paths S T X x) (hg : Measurable g)
    (hi : MemLp (Function.uncurry (observed X g)) 2 (clock S.P T))
    (q : ℝ × E →ᵇ ℝ) (n : ℕ) :
    Tendsto (fun i => cost S.P (t' i) (observed X g) (sampled X q (t' i) n))
      atTop (𝓝 (cost S.P t (observed X g) (sampled X q t n))) := by
  simp_rw [← paid_integral ht htT hx hi, ← fun i => paid_integral (hp i).1 (hp i).2 hx hi]
  exact tendsto_integral_of_dominated_convergence
    (fun p => 2 * (observed X g p.1 p.2)^2 + 2 * ‖q‖^2)
    (fun i => (paid_meas hx hg q n (t' i)).aestronglyMeasurable)
    ((hi.integrable_sq.const_mul 2).add (integrable_const _))
    (fun i => Eventually.of_forall (paid_bound X g q n (hp i).1))
    (paid_converge ht htT hc hp hx q n)

theorem SquareTests.of_tendsto (ht : 0 < t) (htT : t ≤ T) (hc : Tendsto t' atTop (𝓝 t))
    (hp : ∀ i, t' i ∈ Ioc 0 T) (hx : Paths S T X x) (hW : IsBrownian S T W)
    (hg : Measurable g) (hi : MemLp (Function.uncurry (observed X g)) 2 (clock S.P T))
    (hm : ∀ s ∈ Icc 0 T, Measurable (M s))
    (hm' : ∀ᵐ ω ∂S.P, ContinuousOn (fun r => M r ω) (Icc 0 T))
    (hb : ∀ i, SquareTests S W X g (t' i) K (M (t' i))) :
    SquareTests S W X g t K (M t) := by
  intro q n B hB
  exact le_of_tendsto_of_tendsto' (cap_converge ⟨ht.le,htT⟩ hc
      (fun i => ⟨(hp i).1.le,(hp i).2⟩) hx hW hm hm' q n hB)
    ((cost_converge ht htT hc hp hx hg hi q n).const_mul K)
    (fun i => hb i q n B hB)

/-- A dyadic endpoint of the full time horizon (excluding zero).
No equality for an arbitrary terminal time is presumed. -/
def DyadicEnd (T t : ℝ) : Prop :=
  ∃ n k : ℕ, 0 < n ∧ 0 < k ∧ k ≤ 2^n ∧ node (Lag.mesh T n) k = t

lemma dyadic_limit (ht : 0 < t) (htT : t ≤ T) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 t) ∧ (∀ i, u i ∈ Ioc 0 T) ∧
      ∀ i, DyadicEnd T (u i) := by
  have hT := ht.trans_le htT
  have hex (n : ℕ) : ∃ k < 2^(n+1), t ∈ Lag.B (Lag.mesh T (n+1)) k :=
    Lag.cover (Lag.mesh_pos hT _).le _ (by rw [Lag.domain]; exact ⟨ht,htT⟩)
  choose k hk hmem using hex
  let u := fun i => node (Lag.mesh T (i+1)) (k i+1)
  have hlo (i) : t ≤ u i := by simpa only [u,node,Nat.cast_succ] using (hmem i).2
  have hhi (i) : u i ≤ t + Lag.mesh T (i+1) := by
    unfold u
    rw [node_succ]
    exact add_le_add_left (hmem i).1.le _
  have hconv : Tendsto (fun i => t + Lag.mesh T (i+1)) atTop (𝓝 t) := by
    simpa using ((Lag.mesh_limit T).comp (tendsto_add_atTop_nat 1)).const_add t
  refine ⟨u,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv hlo hhi,?_,?_⟩
  · exact fun i => ⟨ht.trans_le (hlo i),
      (node_mem (show T ∈ Icc 0 T from ⟨hT.le,le_rfl⟩) (Nat.succ_le_of_lt (hk i))).2⟩
  exact fun i => ⟨i+1,k i+1,Nat.succ_pos _,Nat.succ_pos _,Nat.succ_le_of_lt (hk i),rfl⟩

theorem SquareTests.of_dyadic (ht : 0 < t) (htT : t ≤ T)
    (hx : Paths S T X x) (hW : IsBrownian S T W) (hg : Measurable g)
    (hi : MemLp (Function.uncurry (observed X g)) 2 (clock S.P T))
    (hm : ∀ s ∈ Icc 0 T, Measurable (M s))
    (hm' : ∀ᵐ ω ∂S.P, ContinuousOn (fun r => M r ω) (Icc 0 T))
    (hb : ∀ u, DyadicEnd T u → SquareTests S W X g u K (M u)) :
    SquareTests S W X g t K (M t) := by
  obtain ⟨u,hu,hp,hd⟩ := dyadic_limit ht htT
  exact SquareTests.of_tendsto ht htT hu hp hx hW hg hi hm hm' (fun i => hb _ (hd i))

end LSV.Identification
