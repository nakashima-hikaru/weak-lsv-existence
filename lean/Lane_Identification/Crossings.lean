module

public import Lane_Identification.LiftCalculus

@[expose] public section

/-!
# Discrete crossing bounds on the finite filtration

No stopping-time theorem or completeness of the filtration is required:
test at first crossings on finite subsets of a countable dense time grid.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal

namespace LSV.Identification

variable {S : Basis} {T : ℝ} {X : Proc S ℝ} {x : ℝ} {c : ℝ}
  {E : Icc (0:ℝ) T → Set S.Ω}

def crossings (E : Icc (0:ℝ) T → Set S.Ω) (g : Finset (Icc (0:ℝ) T)) : Set S.Ω :=
  ⋃ s ∈ g, E s

lemma crossing_past (he : ∀ t : Icc (0:ℝ) T, MeasurableSet[S.F t] (E t))
    {a : ℝ} {g : Finset (Icc (0:ℝ) T)} (ha : ∀ s ∈ g, (s:ℝ) ≤ a) :
    MeasurableSet[S.F a] (crossings (S := S) E g) :=
  MeasurableSet.biUnion g.countable_toSet (fun s hs => S.F.mono (ha s hs) _ (he s))

lemma crossing_insert (E : Icc (0:ℝ) T → Set S.Ω) (a : Icc (0:ℝ) T)
    (g : Finset (Icc (0:ℝ) T)) :
    crossings (S := S) E (insert a g) =
      crossings (S := S) E g ∪ (E a \ crossings (S := S) E g) := by
  unfold crossings
  rw [Finset.set_biUnion_insert,union_sdiff_self,union_comm]

lemma low_crossings (h : SuperOn S T X) (he : ∀ t : Icc (0:ℝ) T, MeasurableSet[S.F t] (E t))
    (hl : ∀ t, ∀ ω ∈ E t, X t ω ≤ c) (g : Finset (Icc (0:ℝ) T)) :
    (∫ ω in crossings (S := S) E g, X T ω ∂S.P) ≤
      ∫ _ in crossings (S := S) E g, c ∂S.P := by
  induction g using Finset.induction_on_max with
  | empty => simp [crossings]
  | insert a g hg ih =>
    have hm := MeasurableSet.diff (he a) (crossing_past he fun s hs => (hg s hs).le)
    have hm' := S.F.le a _ hm
    have hi := h.1 T ⟨a.property.1.trans a.property.2,le_rfl⟩
    rw [crossing_insert, setIntegral_union disjoint_sdiff_right hm' hi.integrableOn hi.integrableOn,
      setIntegral_union disjoint_sdiff_right hm' (integrable_const c).integrableOn
        (integrable_const c).integrableOn]
    exact add_le_add ih ((h.2 _ _ a.property.1 a.property.2 le_rfl _ hm).trans
      (setIntegral_mono_on (h.1 _ a.property).integrableOn (integrable_const c).integrableOn
        hm' fun ω hω => hl a ω hω.1))

lemma high_crossings (h : SuperOn S T X) (he : ∀ t : Icc (0:ℝ) T, MeasurableSet[S.F t] (E t))
    (hl : ∀ t, ∀ ω ∈ E t, c ≤ X t ω) (g : Finset (Icc (0:ℝ) T))
    (u : Icc (0:ℝ) T) (hu : ∀ s ∈ g, s ≤ u) :
    (∫ _ in crossings (S := S) E g, c ∂S.P) +
      (∫ ω in (crossings (S := S) E g)ᶜ, X u ω ∂S.P) ≤ ∫ ω, X 0 ω ∂S.P := by
  induction g using Finset.induction_on_max generalizing u with
  | empty =>
    simpa [crossings] using h.2 0 u le_rfl u.property.1 u.property.2 univ MeasurableSet.univ
  | insert a g hg ih =>
    let R := crossings (S := S) E g
    let D := E a \ R
    have hr : MeasurableSet[S.F a] R := crossing_past he fun s hs => (hg s hs).le
    have hm : MeasurableSet[S.F a] D := MeasurableSet.diff (he a) hr
    have hm' := S.F.le a _ hm
    have hi := h.1 _ a.property
    have hd : D ⊆ Rᶜ := fun _ h => h.2
    have hj := setIntegral_mono_on (integrable_const c).integrableOn hi.integrableOn
        hm' (fun ω hω => hl a ω hω.1)
    have hk := h.2 _ _ a.property.1 (hu a (Finset.mem_insert_self _ _)) u.property.2 _
      (hr.union hm).compl
    have hsplit : (R ∪ D)ᶜ = Rᶜ \ D := by ext ω; simp
    rw [hsplit, setIntegral_sdiff hm' hi.integrableOn hd] at hk
    rw [crossing_insert,setIntegral_union disjoint_sdiff_right hm'
      (integrable_const c).integrableOn (integrable_const c).integrableOn]
    change (_ + _) + (∫ ω in (R ∪ D)ᶜ, X u ω ∂S.P) ≤ _
    rw [hsplit]
    have old := ih a fun s hs => (hg s hs).le
    unfold D R at *
    linarith

lemma countable_crossings (he : ∀ t : Icc (0:ℝ) T, MeasurableSet[S.F t] (E t))
    {f : S.Ω → ℝ} (hi : Integrable f S.P) {C : ℝ}
    (hb : ∀ g : Finset (Icc (0:ℝ) T), (∫ ω in crossings (S := S) E g, f ω ∂S.P) ≤ C)
    (q : ℕ → Icc (0:ℝ) T) :
    (∫ ω in ⋃ n, E (q n), f ω ∂S.P) ≤ C := by
  let R (n : ℕ) := crossings (S := S) E ((Finset.range n).image q)
  have hm (n) : MeasurableSet (R n) :=
    S.F.le T _ (crossing_past he fun s _ => s.property.2)
  have hmon : Monotone R := by
    intro i j hij ω h
    obtain ⟨s,hs,hω⟩ := mem_iUnion₂.mp h
    exact mem_iUnion₂.mpr ⟨s,Finset.image_mono q (Finset.range_mono hij) hs,hω⟩
  have hh : (⋃ n, E (q n)) = ⋃ n, R n := by
    ext ω
    constructor
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨n+1,mem_iUnion₂.mpr ⟨q n,Finset.mem_image_of_mem q
        (Finset.mem_range.mpr (Nat.lt_succ_self n)),hn⟩⟩
    intro h
    obtain ⟨_,hi⟩ := mem_iUnion.mp h
    obtain ⟨s,hs,hω⟩ := mem_iUnion₂.mp hi
    obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hs
    exact mem_iUnion.mpr ⟨n,hω⟩
  rw [hh]
  exact le_of_tendsto (tendsto_setIntegral_of_monotone hm hmon hi.integrableOn)
    (Eventually.of_forall fun _ => hb _)

lemma strictly_positive (hx : Paths S T X x) (h : SuperOn S T X)
    (hT : 0 ≤ T) (ht : ∀ᵐ ω ∂S.P, 0 < X T ω) :
    ∀ᵐ ω ∂S.P, ∀ t ∈ Icc 0 T, 0 < X t ω := by
  let _ : Nonempty (Icc (0:ℝ) T) := ⟨⟨T,hT,le_rfl⟩⟩
  obtain ⟨q,hq⟩ := TopologicalSpace.exists_dense_seq (Icc (0:ℝ) T)
  let ε (n : ℕ) : ℝ := 1/(n+1:ℝ)
  let E (n : ℕ) (s : Icc (0:ℝ) T) := {ω | X s ω < ε n}
  have he (n : ℕ) (s : Icc (0:ℝ) T) : MeasurableSet[S.F s] (E n s) :=
    measurableSet_lt (hx.adapted _ s.property) measurable_const
  let D := ⋂ n, ⋃ k, E n (q k)
  have hd : MeasurableSet D := MeasurableSet.iInter fun n =>
    MeasurableSet.iUnion fun k => S.F.le _ _ (he n (q k))
  have hi := h.1 T ⟨hT,le_rfl⟩
  have hn : 0 ≤ᵐ[S.P] X T := ht.mono fun _ hp => hp.le
  have hz : (∫ ω in D, X T ω ∂S.P) ≤ 0 := by
    refine ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun n => ?_)
    have hs : D ⊆ ⋃ k, E n (q k) := iInter_subset _ n
    refine (setIntegral_mono_set hi.integrableOn (ae_restrict_of_ae hn)
      (Eventually.of_forall hs)).trans (countable_crossings (he n) hi ?_ q)
    intro g
    refine (low_crossings h (he n) (c := ε n) (fun _ _ hω => le_of_lt hω) g).trans ?_
    rw [setIntegral_const,smul_eq_mul]
    exact mul_le_of_le_one_left (show 0 ≤ ε n by unfold ε; positivity) measureReal_le_one
  have hz' := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hn)
    hi.integrableOn).mp (hz.antisymm (integral_nonneg_of_ae (ae_restrict_of_ae hn)))
  filter_upwards [(ae_restrict_iff' hd).mp hz',hx.paths,ht] with ω hω hc hpos t htm
  by_contra! hle
  refine hpos.ne' (hω ?_)
  apply mem_iInter.mpr
  intro n
  have hopen : IsOpen {s : Icc (0:ℝ) T | X s ω < ε n} :=
    isOpen_lt hc.domRestrict continuous_const
  exact mem_iUnion.mpr (hq.exists_mem_open hopen ⟨⟨t,htm⟩, lt_of_le_of_lt hle
    (show 0 < ε n by unfold ε; positivity)⟩)

lemma below_one (hx : Paths S T X x) (hT : 0 ≤ T) (h0 : x < 1)
    (hu : ∀ᵐ ω ∂S.P, ∀ t ∈ Icc 0 T, X t ω ≤ 1)
    (h : ∀ ε : ℝ, 0 < ε →
      SuperOn S T (fun t ω => 1/(1+ε-X t ω))) :
    ∀ᵐ ω ∂S.P, ∀ t ∈ Icc 0 T, X t ω < 1 := by
  let _ : Nonempty (Icc (0:ℝ) T) := ⟨⟨T,hT,le_rfl⟩⟩
  obtain ⟨q,hq⟩ := TopologicalSpace.exists_dense_seq (Icc (0:ℝ) T)
  let ε (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  let E (n : ℕ) (s : Icc (0:ℝ) T) := {ω | 1-ε n < X s ω}
  have he (n : ℕ) (s : Icc (0:ℝ) T) : MeasurableSet[S.F s] (E n s) :=
    measurableSet_lt measurable_const (hx.adapted _ s.property)
  let D := ⋂ n, ⋃ k, E n (q k)
  have hz : S.P.real D ≤ 0 := by
    have hm : Tendsto (fun n => 2 * ε n * (1/(1+ε n-x))) atTop (𝓝 0) := by
      have hh : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using ((tendsto_const_nhds (x := (2:ℝ))).mul hh).mul
        ((tendsto_const_nhds (x := (1:ℝ))).div ((tendsto_const_nhds.add hh).sub tendsto_const_nhds)
          (show (1:ℝ)+0-x ≠ 0 by linarith))
    refine ge_of_tendsto hm (Eventually.of_forall fun n => ?_)
    let c := 1/(2*ε n)
    let Y (s : ℝ) (ω : S.Ω) := 1/(1+ε n-X s ω)
    have hy : SuperOn S T Y := h _ (hε n)
    have hpos : ∀ᵐ ω ∂S.P, 0 ≤ Y T ω := by
      filter_upwards [hu] with ω hu'
      exact one_div_nonneg.mpr (by linarith [hu' T ⟨hT,le_rfl⟩,hε n])
    let F (s : Icc (0:ℝ) T) := E n s ∩ {ω | X s ω ≤ 1}
    have hf (s : Icc (0:ℝ) T) : MeasurableSet[S.F s] (F s) :=
      (he n s).inter (measurableSet_le (hx.adapted _ s.property) measurable_const)
    have hsub : D ≤ᵐ[S.P] ⋃ k, F (q k) := by
      filter_upwards [hu] with ω hω hD
      obtain ⟨k,hk⟩ := mem_iUnion.mp (mem_iInter.mp hD n)
      exact mem_iUnion.mpr ⟨k,hk,hω _ (q k).property⟩
    have hb : (∫ _ in D, c ∂S.P) ≤ 1/(1+ε n-x) := by
      refine (setIntegral_mono_set (integrable_const c).integrableOn
        (Eventually.of_forall fun ω => show 0 ≤ c by unfold c; have := hε n; positivity)
        hsub).trans (countable_crossings hf (integrable_const c) ?_ q)
      intro g
      have hlow (s : Icc (0:ℝ) T) (ω) (hω : ω ∈ F s) : c ≤ Y s ω := by
        have hh : 1-ε n < X s ω := hω.1
        have hl : X s ω ≤ 1 := hω.2
        exact one_div_le_one_div_of_le (by linarith [hε n]) (by linarith)
      have hcc := high_crossings hy hf hlow g ⟨T,hT,le_rfl⟩ (fun s _ => s.property.2)
      have hbb := le_trans (le_add_of_nonneg_right
        (integral_nonneg_of_ae (ae_restrict_of_ae hpos))) hcc
      have hz0 : Y 0 =ᵐ[S.P] fun _ => 1/(1+ε n-x) := hx.starts.mono fun ω hh => by
        simp [Y,hh]
      rw [integral_congr_ae hz0,integral_const] at hbb
      simpa using hbb
    rw [setIntegral_const,smul_eq_mul,show c = 1/(2*ε n) from rfl,← div_eq_mul_one_div] at hb
    rw [mul_comm]
    exact (div_le_iff₀ (mul_pos (by norm_num) (hε n))).mp hb
  have hz' : ∀ᵐ ω ∂S.P, ω ∉ D := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using
      (measureReal_eq_zero_iff (μ := S.P) (s := D)).mp (hz.antisymm measureReal_nonneg)
  filter_upwards [hx.paths,hz'] with ω hc hω t ht
  by_contra! hle
  apply hω
  apply mem_iInter.mpr
  intro n
  have hopen : IsOpen {s : Icc (0:ℝ) T | 1-ε n < X s ω} := isOpen_lt continuous_const hc.domRestrict
  exact mem_iUnion.mpr (hq.exists_mem_open hopen
    ⟨⟨t,ht⟩,show 1-ε n < X t ω by linarith [hε n]⟩)

end LSV.Identification
