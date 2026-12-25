module

public import Lane_Identification.JointLimit

@[expose] public section

/-!
# §8. One delayed grid and its capped quadratic comparison

The auxiliary terminal mark is never an integrator. The only inputs involving
the true price Brownian motion are its mesh increments, with their actual
one-step coupling errors. Both time depth and Bernstein degree are explicit.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open scoped ENNReal BoundedContinuousFunction unitInterval

namespace LSV.Identification

open RateControl

variable {Z : Type*} {E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Ω → JointSpace Z} {d : Ω × ℝ → ℝ}
    {ℱ : Filtration I m} {X Y ξ : ℕ → Ω → ℝ} {a : Ω × ℝ → ℝ}
    {h ρ B t κ δ : ℝ} {N N' k j r n : ℕ} {y : ℝ → Z → E} {W : ℝ → Z → ℝ}

omit [IsProbabilityMeasure P] in
lemma FineMoments.shorten {ℬ : Filtration ℕ m}
    (hm : FineMoments P ℬ X Y ξ a h N δ κ) (he : N' ≤ N) :
    FineMoments P ℬ X Y ξ a h N' δ κ :=
  ⟨fun k hk => hm.adaptedX k (hk.trans_le he),fun k hk => hm.adaptedY k (hk.trans_le he),
    fun k hk => hm.squareX k (hk.trans_le he),fun k hk => hm.squareY k (hk.trans_le he),
    fun k hk => hm.squareξ k (hk.trans_le he),fun k hk => hm.centerX k (hk.trans_le he),
    fun k hk => hm.centerY k (hk.trans_le he),fun k hk => hm.bracket k (hk.trans_le he),
    fun k hk => hm.gaussian k (hk.trans_le he),fun k hk => hm.cross k (hk.trans_le he),
    fun k hk => hm.coupling k (hk.trans_le he)⟩

def billGrid (J : Ω → JointSpace Z) (d : Ω × ℝ → ℝ) (t : ℝ) (ω : Ω) :=
  readU t (J ω) - readU 0 (J ω) + ∫ s in Ioc 0 t, d (ω,s)

omit [IsProbabilityMeasure P] in
lemma block_telescope (D : GridStop.Dynamics P ℱ (Prod.fst ∘ J))
    (hd : Function.uncurry D.d =ᵐ[P.prod dt₁] d)
    (hh : 0 ≤ h) (he : node h N = t) (ht : t ≤ 1) :
    ∀ᵐ ω ∂P, (∑ k ∈ Finset.range N, blockInc D.M h k ω) = billGrid J d t ω := by
  have hc : ∀ᵐ ω ∂P, ∀ᵐ s ∂dt₁, D.d ω s = d (ω,s) := by
    exact Measure.ae_ae_of_ae_prod hd
  have hs : (stamp h N : ℝ) = t := (coe_stamp hh (he.le.trans ht) le_rfl).trans he
  have hz : stamp h 0 = 0 := Subtype.ext (by
    rw [coe_stamp hh (he.le.trans ht) (Nat.zero_le _)]
    simp [node])
  filter_upwards [D.increment,hc] with ω hw heq
  have hf : ∀ᵐ s ∂volume.restrict (Ioc 0 t), D.d ω s = d (ω,s) :=
    ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht)) heq
  change (∑ k ∈ Finset.range N, (D.M (stamp h (k+1)) ω - D.M (stamp h k) ω)) = _
  rw [Finset.sum_range_sub (fun k => D.M (stamp h k) ω), hz,hw,hw]
  have hh' : stamp h N = projIcc (0:ℝ) 1 zero_le_one t := by rw [← he]; rfl
  unfold GridStop.clock
  rw [hs,integral_congr_ae hf]
  simp [billGrid,readU,hh']

omit [IsProbabilityMeasure P] in
lemma watch_adapted (D : GridStop.Dynamics P ℱ (Prod.fst ∘ J))
    (q : ℝ × ℝ × E →ᵇ ℝ)
    (hy : ∀ i < N*r, Measurable[ℱ (stamp h i)]
      (fun ω => y (node h i) (baseRead J ω)))
    (hh : 0 ≤ h) (he : ρ = node h r) (hr : 0 < r) (hk : k < N) :
    Measurable[gridPast ℱ hh (k*r)] (watch y q ρ k ∘ J) := by
  have he' : node ρ k = node h (k*r) := (node_refine he k).symm
  unfold watch
  simp only [Function.comp_def,he']
  exact q.continuous.measurable.comp (measurable_const.prodMk
    ((D.adapted (stamp h (k*r))).prodMk (hy _ (Nat.mul_lt_mul_of_pos_right hk hr))))

variable [MeasurableSpace Z] [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z]

omit [SecondCountableTopology Z] in
lemma price_bill_cap
    (hJ : Measurable J) (hy : ∀ s, Continuous (y s)) (hW : ∀ s, Continuous (W s))
    (q : ℝ × ℝ × E →ᵇ ℝ) (hB : 0 ≤ B) (ht : t ≤ 1)
    (hd : Integrable d (P.prod dt₁))
    (hi : MemLp (fun ω => billGrid J d t ω -
       summed (fun s ω => W s (baseRead J ω)) (fun k => watch y q ρ k ∘ J) ρ N ω) 2 P) :
    score P t B (partialPay y W q ρ N t ∘ J) d ≤
      ∫ ω, (billGrid J d t ω -
        summed (fun s ω => W s (baseRead J ω)) (fun k => watch y q ρ k ∘ J) ρ N ω)^2 ∂P := by
  have hb := bill_int ((partialPay_stable q hy hW ρ N t).1.comp hJ)
    (hd.mono_measure (segment_mono P ht)) hB
  refine integral_mono hb hi.integrable_sq fun ω => (min_le_left _ _).trans ?_
  apply le_of_eq
  apply congrArg (· ^ 2)
  change (readU t (J ω) - readU 0 (J ω) - summed (fun s z => W s z.2)
      (watch y q ρ) ρ N (J ω)) + (∫ s in Ioc 0 t, d (ω,s)) =
    readU t (J ω) - readU 0 (J ω) + (∫ s in Ioc 0 t, d (ω,s)) -
      summed (fun s z => W s z.2) (watch y q ρ) ρ N (J ω)
  ring

/-- Data supplied by a delayed grid of time depth j and spatial degree n.
Here κ and the auxiliary mark can depend on the coupling accuracy δ.
The adaptation condition is only at **left** observation nodes. -/
def GridPacket (P : Measure Ω) (J : Ω → JointSpace Z) (d : Ω × ℝ → ℝ)
    (y : ℝ → Z → E) (W : ℝ → Z → ℝ) (n j : ℕ) (δ : ℝ) : Prop :=
  let h := Lag.mesh 1 j
  ∃ (ℱ : Filtration I m) (D : GridStop.Dynamics P ℱ (Prod.fst ∘ J))
    (Y ξ : ℕ → Ω → ℝ) (κ : ℝ),
    κ ≤ δ^2 ∧ Function.uncurry D.d =ᵐ[P.prod dt₁] d ∧
    Function.uncurry D.a =ᵐ[P.prod dt₁]
      (fun p => (1 - stateRead J p + (n:ℝ)⁻¹) * d p) ∧
    (∀ i < 2^j, Measurable[ℱ (stamp h i)] (fun ω => y (node h i) (baseRead J ω))) ∧
    (∀ᵐ ω ∂P, ∀ i < 2^j,
      Y i ω = W (node h (i+1)) (baseRead J ω) - W (node h i) (baseRead J ω)) ∧
    FineMoments P (gridPast ℱ (Lag.mesh_pos zero_lt_one j).le) (blockInc D.M h)
      Y ξ (Function.uncurry D.a) h (2^j) δ κ

omit [SecondCountableTopology Z] in
theorem GridPacket.bound (hp : GridPacket P J d y W n j δ)
    (hJ : Measurable J) (hy : ∀ s, Continuous (y s)) (hW : ∀ s, Continuous (W s))
    (q : ℝ × ℝ × E →ᵇ ℝ) (hB : 0 ≤ B) (ht : t ≤ 1)
    (hd : Integrable d (P.prod dt₁)) (hδ : 0 < δ)
    (hu : ∀ᵐ p ∂P.prod dt₁, stateRead J p ∈ Icc (0:ℝ) 1)
    (hn : ∀ᵐ p ∂P.prod dt₁, 0 ≤ d p)
    (hr : 0 < r) (he : ρ = node (Lag.mesh 1 j) r)
    (hN : N*r ≤ 2^j) (ht' : node ρ N = t) :
    score P t B (partialPay y W q ρ N t ∘ J) d ≤
      energy P t (rootGrid J d n) (tiled (watch y q ρ) ρ N ∘ observeClock J) +
        δ * (‖q‖ * (2 * (∫ p, d p ∂P.prod dt₁) + 3)) := by
  obtain ⟨ℱ,D,Y,ξ,κ,hκ,hdr,ha,hknown,hw,hfine⟩ := hp
  let h := Lag.mesh 1 j
  have hh : 0 ≤ h := (Lag.mesh_pos zero_lt_one j).le
  have hs := segment_mono P ht
  have hnn : ∀ᵐ p ∂segmentLaw P 0 1, 0 ≤ Function.uncurry D.a p := by
    filter_upwards [hu,hn,ha] with p u d e
    rw [e]
    exact mul_nonneg (add_nonneg (sub_nonneg.mpr u.2) (by positivity)) d
  have hnnt := ae_mono hs hnn
  have hsum := block_telescope D hdr hh ((node_refine he N).trans ht') ht
  let G := fun k => watch y q ρ k ∘ J
  let w := fun s ω => W s (baseRead J ω)
  have hga (k) (hk : k < N) :
      Measurable[gridPast ℱ hh (k*r)] (G k) :=
    watch_adapted D q (fun i hi => hknown i (hi.trans_le hN)) hh he hr hk
  have hgb (k) (_ : k < N) (ω) : |G k ω| ≤ ‖q‖ :=
    (Real.norm_eq_abs _).ge.trans (q.norm_coe_le_norm _)
  have hi := D.integrable_a.mono_measure hs
  obtain ⟨hmem,hbound⟩ := (hfine.shorten hN).test (M := billGrid J d t) (W := w) hh he
    hr ht' hga hgb (norm_nonneg _) hδ hi hnnt hsum
    (hw.mono fun ω hω k hk => hω k (hk.trans_le hN))
  have hid :
      (∫ p, (√(Function.uncurry D.a p) - tiled G ρ N p)^2 ∂segmentLaw P 0 t) =
      energy P t (rootGrid J d n) (tiled (watch y q ρ) ρ N ∘ observeClock J) := by
    apply integral_congr_ae
    filter_upwards [ae_mono hs ha] with p e
    rw [e]
    rfl
  have hmass : (∫ p, Function.uncurry D.a p ∂segmentLaw P 0 t) ≤
      2 * ∫ p, d p ∂P.prod dt₁ := by
    refine (integral_mono_measure hs hnn D.integrable_a).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_ae D.integrable_a (hd.const_mul 2) ?_
    filter_upwards [hdr] with p hpd
    rw [← hpd]
    exact D.bracket_le p.1 p.2
  have hrt : √κ ≤ δ := (Real.sqrt_le_sqrt hκ).trans (Real.sqrt_sq hδ.le).le
  refine (price_bill_cap hJ hy hW q hB ht hd hmem).trans ?_
  rw [← hid]
  refine (sub_le_iff_le_add'.1 (le_trans (le_abs_self _) hbound)).trans ?_
  have hl : ‖q‖*δ*((∫ p, Function.uncurry D.a p ∂segmentLaw P 0 t) + t)
      ≤ ‖q‖*δ*(2*(∫ p, d p ∂P.prod dt₁)+1) :=
    mul_le_mul_of_nonneg_left (add_le_add hmass ht) (by positivity)
  have hl' : 2*‖q‖*√κ*t ≤ 2*‖q‖*δ*1 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hrt (by positivity)) ht
      ((node_nonneg (show 0 ≤ ρ by rw [he]; exact node_nonneg hh r) N).trans ht'.le) (by positivity)
  linarith only [hl,hl']

end LSV.Identification
