module

public import Lane_Identification.SimpleIntegral

@[expose] public section

/-!
# §8. Real past versions and left endpoint observations

Continuity is only required almost surely. We do not enlarge the filtration
to declare an arbitrary bad path event measurable in the past. Instead, a
countable sequence of past evaluations produces a genuinely past-measurable
version on every block.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open scoped ENNReal

namespace LSV.Identification

variable {S : Basis} {T s t δ : ℝ} {N : ℕ}
  {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {X : Proc S E} {x : E}

def stair (δ : ℝ) (N : ℕ) (a : ℕ → E) (s : ℝ) : E :=
  ∑ k ∈ Finset.range N, (Lag.B δ k).indicator (fun _ => a k) s

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma stair_eq (hδ : 0 ≤ δ) {k : ℕ} (hk : k < N)
    (hs : s ∈ Lag.B δ k) (a : ℕ → E) : stair δ N a s = a k := by
  unfold stair
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk), indicator_of_mem hs]
  intro j _ hj
  apply indicator_of_notMem
  intro hs'
  rcases lt_or_gt_of_ne hj with hj|hj
  · exact Set.disjoint_left.mp (Lag.separate hδ hj) hs' hs
  · exact Set.disjoint_left.mp (Lag.separate hδ hj) hs hs'

lemma stair_meas {Ω : Type} [MeasurableSpace Ω] {a : ℕ → Ω → E}
    (hm : ∀ k < N, Measurable (a k)) (δ : ℝ) :
    Measurable (fun p : Ω × ℝ => stair δ N (fun k => a k p.1) p.2) := by
  unfold stair
  refine Finset.measurable_fun_sum _ fun k hk => ?_
  simp only [Set.indicator]
  exact Measurable.ite (measurable_snd (Lag.measurable_B δ k))
    ((hm k (Finset.mem_range.mp hk)).comp measurable_fst) measurable_const

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma stair_limit (ht : 0 < t) (hs : s ∈ Ioc 0 t) {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 t)) :
    Tendsto (fun n => stair (Lag.mesh t n) (2^n)
      (fun k => g (node (Lag.mesh t n) k)) s) atTop (𝓝 (g s)) := by
  have hex (n : ℕ) : ∃ k < 2^n, s ∈ Lag.B (Lag.mesh t n) k :=
    Lag.cover (Lag.mesh_pos ht n).le _ (by rwa [Lag.domain])
  choose k hk ha using hex
  let d := fun n => node (Lag.mesh t n) (k n)
  have hlo (n) : s - Lag.mesh t n ≤ d n := by
    have h : s ≤ node (Lag.mesh t n) (k n + 1) := by
      simpa only [Lag.B,node,Nat.cast_succ] using (ha n).2
    rw [node_succ] at h
    exact sub_le_iff_le_add.mpr h
  have hhi (n) : d n ≤ s := (ha n).1.le
  have hd : Tendsto d atTop (𝓝 (s)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (tendsto_const_nhds (x := s)).sub (Lag.mesh_limit t))
      tendsto_const_nhds hlo hhi
  have hd' : Tendsto d atTop (𝓝[Icc 0 t] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hd,Eventually.of_forall fun n =>
      ⟨node_nonneg (Lag.mesh_pos ht n).le _,(hhi n).trans hs.2⟩⟩
  apply ((hg s ⟨hs.1.le, hs.2⟩).tendsto.comp hd').congr'
  exact Eventually.of_forall fun n => (stair_eq (Lag.mesh_pos ht n).le (hk n) (ha n)
    (fun k => g (node (Lag.mesh t n) k))).symm

def observed (X : Proc S E) (g : ℝ × E → ℝ) (ω : S.Ω) (r : ℝ) := g (r,X r ω)

omit [BorelSpace E] [SecondCountableTopology E] in
lemma observed_meas {g : ℝ × E → ℝ} (hx : Paths S T X x) (hg : Measurable g) :
    Measurable (Function.uncurry (observed X g)) :=
  hg.comp (measurable_snd.prodMk (hx.joint.comp measurable_swap))

lemma mean_meas {Ω : Type} [MeasurableSpace Ω] {f : Ω → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) (δ : ℝ) (k : ℕ) :
    Measurable (fun ω => meanBefore (f ω) δ k) := by
  cases k with
  | zero => simp only [meanBefore, ite_true]; exact measurable_const
  | succ k =>
    simp_rw [Lag.average_succ]
    exact (hf.stronglyMeasurable.integral_prod_right
      (ν := volume.restrict (Lag.B δ k))).measurable.div_const _

omit [BorelSpace E] [SecondCountableTopology E] in
lemma left_known (hx : Paths S T X x) (hδ : 0 ≤ δ) {k : ℕ} (hk : k < N)
    (hT : node δ N ≤ T) :
    Measurable[S.F (node δ k)] (X (node δ k)) :=
  hx.adapted _ ⟨node_nonneg hδ _, (node_mono hδ hk.le).trans hT⟩

variable [CompleteSpace E]

theorem past_version (hx : Paths S T X x) (hs : 0 < s) (hsT : s ≤ T) :
    ∃ Y : S.Ω → ℝ → E,
      Measurable[(S.F s).prod (inferInstance : MeasurableSpace ℝ)] (Function.uncurry Y) ∧
      ∀ᵐ ω ∂S.P, ∀ r ∈ Ioc 0 s, Y ω r = X r ω := by
  let a (n k : ℕ) := X (node (Lag.mesh s n) k)
  let F (n : ℕ) (p : S.Ω × ℝ) :=
    stair (Lag.mesh s n) (2^n) (fun k => a n k p.1) p.2
  have hm (n : ℕ) :
      Measurable[(S.F s).prod (inferInstance : MeasurableSpace ℝ)] (F n) := by
    let _ : MeasurableSpace S.Ω := S.F s
    apply stair_meas (a := a n)
    intro k hk
    have hst : node (Lag.mesh s n) k ≤ s :=
      (node_mono (Lag.mesh_pos hs n).le hk.le).trans (last_node s n).le
    exact (hx.adapted _ ⟨node_nonneg (Lag.mesh_pos hs n).le _,hst.trans hsT⟩).mono
      (S.F.mono hst) le_rfl
  refine ⟨fun ω r => atTop.limUnder (fun n => F n (ω,r)), ?_, ?_⟩
  · let _ : MeasurableSpace S.Ω := S.F s
    exact (StronglyMeasurable.limUnder (l := atTop) (f := F)
      (fun n => (hm n).stronglyMeasurable)).measurable
  filter_upwards [hx.paths] with ω hω
  intro r hr
  exact (stair_limit hs hr (hω.mono (Icc_subset_Icc_right hsT))).limUnder_eq

theorem mean_known (hx : Paths S T X x) {g : ℝ × E → ℝ} (hg : Measurable g)
    (hδ : 0 < δ) (hT : node δ N ≤ T) {k : ℕ} (hk : k < N) :
    KnownAt S (node δ k) (fun ω => meanBefore (observed X g ω) δ k) := by
  cases k with
  | zero =>
    refine ⟨fun _ => 0, measurable_const, Eventually.of_forall fun ω => ?_⟩
    simp [meanBefore]
  | succ k =>
    have hpos : 0 < node δ (k+1) := by unfold node; positivity
    obtain ⟨Y,hY,he⟩ := past_version hx hpos ((node_mono hδ.le hk.le).trans hT)
    let F := fun ω r => g (r,Y ω r)
    refine ⟨fun ω => meanBefore (F ω) δ (k+1), ?_, ?_⟩
    · let _ : MeasurableSpace S.Ω := S.F (node δ (k+1))
      apply mean_meas (f := F)
      exact hg.comp (measurable_snd.prodMk hY)
    filter_upwards [he] with ω hω
    simp only [Lag.average_succ]
    congr 1
    apply setIntegral_congr_fun (Lag.measurable_B δ k)
    intro r hr
    have hr' : r ∈ Ioc 0 (node δ (k+1)) := Lag.subset hδ.le (Nat.lt_succ_self k) hr
    simp only [F,observed,hω r hr']

end LSV.Identification
