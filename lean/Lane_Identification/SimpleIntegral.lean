module

public import Lane_Identification.Increment

@[expose] public section

/-!
# §8. The elementary stochastic integral on a common mesh

The partition can end at any real time in the horizon. Coefficients need
only have a measurable *version* in the left endpoint filtration; no
completeness or right continuity of the filtration is assumed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set LSV.Statement
open scoped ENNReal

namespace LSV.Identification

variable {S : Basis} {T δ : ℝ} {W : Proc S ℝ} {N : ℕ}

def node (δ : ℝ) (k : ℕ) : ℝ := (k:ℝ)*δ

lemma node_zero (δ : ℝ) : node δ 0 = 0 := by simp [node]
lemma node_succ (δ : ℝ) (k : ℕ) : node δ (k+1) = node δ k + δ := by
  simp [node,add_mul]
lemma node_nonneg (h : 0 ≤ δ) (k : ℕ) : 0 ≤ node δ k := by unfold node; positivity
lemma node_mono (h : 0 ≤ δ) {i j : ℕ} (hij : i ≤ j) :
    node δ i ≤ node δ j :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) h

lemma last_node (t : ℝ) (n : ℕ) : node (Lag.mesh t n) (2^n) = t := by
  unfold node Lag.mesh
  push_cast
  rw [mul_div_cancel₀ _ (by positivity)]

def integralSum (W : Proc S ℝ) (δ : ℝ) (N : ℕ) (X : ℕ → S.Ω → ℝ)
    (ω : S.Ω) : ℝ :=
  ∑ k ∈ Finset.range N, X k ω * inc W (node δ k) (node δ (k+1)) ω

lemma integralSum_succ (W : Proc S ℝ) (δ : ℝ) (N : ℕ) (X : ℕ → S.Ω → ℝ) :
    integralSum W δ (N+1) X =
      fun ω => integralSum W δ N X ω + X N ω * inc W (node δ N) (node δ (N+1)) ω := by
  funext ω
  simp [integralSum, Finset.sum_range_succ]

lemma integralSum_sub (W : Proc S ℝ) (δ : ℝ) (N : ℕ) (X Y : ℕ → S.Ω → ℝ) :
    integralSum W δ N (X - Y) = fun ω => integralSum W δ N X ω - integralSum W δ N Y ω := by
  funext ω
  simp [integralSum, sub_mul, Finset.sum_sub_distrib]

lemma square_add_orthogonal {X Y : S.Ω → ℝ} (hx : MemLp X 2 S.P) (hy : MemLp Y 2 S.P)
    (ho : (∫ ω, X ω * Y ω ∂S.P) = 0) :
    (∫ ω, (X ω + Y ω)^2 ∂S.P) =
      (∫ ω, X ω^2 ∂S.P) + ∫ ω, Y ω^2 ∂S.P := by
  have hi : Integrable (fun ω => X ω * Y ω) S.P := hx.integrable_mul hy
  simp_rw [add_sq, mul_assoc]
  erw [integral_add (hx.integrable_sq.add (hi.const_mul 2)) hy.integrable_sq,
    integral_add hx.integrable_sq (hi.const_mul 2), integral_const_mul, ho, mul_zero, add_zero]

theorem integralSum_isometry (hW : IsBrownian S T W) (hδ : 0 ≤ δ)
    {X : ℕ → S.Ω → ℝ} (hT : node δ N ≤ T)
    (hm : ∀ k < N, Measurable[S.F (node δ k)] (X k))
    (hi : ∀ k < N, MemLp (X k) 2 S.P) :
    Measurable[S.F (node δ N)] (integralSum W δ N X) ∧
    MemLp (integralSum W δ N X) 2 S.P ∧
    (∫ ω, integralSum W δ N X ω ^ 2 ∂S.P) =
      ∑ k ∈ Finset.range N, (∫ ω, (X k ω)^2 ∂S.P) * δ := by
  induction N with
  | zero =>
    have he : integralSum W δ 0 X = (fun _ => 0) := by ext; simp [integralSum]
    rw [he]
    exact ⟨measurable_const, memLp_const 0, by simp⟩
  | succ n ih =>
    have hs := node_nonneg hδ n
    have hst := node_mono hδ (Nat.le_succ n)
    obtain ⟨hm',hi',he⟩ := ih (hst.trans hT)
      (fun k hk => hm k (Nat.lt_succ_of_lt hk)) (fun k hk => hi k (Nat.lt_succ_of_lt hk))
    have hn := hm n (Nat.lt_succ_self n)
    have hin := hi n (Nat.lt_succ_self n)
    obtain ⟨hmul,hsq⟩ := increment_square hW hs hst hT hn hin
    have ho := increment_orthogonal hW hs hst hT hn hin hm' hi'
    rw [integralSum_succ]
    refine ⟨(hm'.mono (S.F.mono hst) le_rfl).add
      ((hn.mono (S.F.mono hst) le_rfl).mul (inc_meas hW hs hst hT)), hi'.add hmul, ?_⟩
    rw [square_add_orthogonal hi' hmul ho, hsq, he, Finset.sum_range_succ, node_succ,
      add_sub_cancel_left]

def KnownAt (S : Basis) (s : ℝ) (X : S.Ω → ℝ) : Prop :=
  ∃ Y : S.Ω → ℝ, Measurable[S.F s] Y ∧ X =ᵐ[S.P] Y

lemma KnownAt.sub {s : ℝ} {X Y : S.Ω → ℝ} (hx : KnownAt S s X)
    (hy : KnownAt S s Y) : KnownAt S s (X - Y) := by
  obtain ⟨X',hm,he⟩ := hx
  obtain ⟨Y',hn,hf⟩ := hy
  exact ⟨X' - Y', hm.sub hn, he.sub hf⟩

theorem integralSum_isometry_ae (hW : IsBrownian S T W) (hδ : 0 ≤ δ)
    {X : ℕ → S.Ω → ℝ} (hT : node δ N ≤ T)
    (hm : ∀ k < N, KnownAt S (node δ k) (X k))
    (hi : ∀ k < N, MemLp (X k) 2 S.P) :
    MemLp (integralSum W δ N X) 2 S.P ∧
    (∫ ω, integralSum W δ N X ω ^ 2 ∂S.P) =
      ∑ k ∈ Finset.range N, (∫ ω, (X k ω)^2 ∂S.P) * δ := by
  have hrep (k : ℕ) : ∃ Y, Measurable[S.F (node δ k)] Y ∧ (k < N → X k =ᵐ[S.P] Y) := by
    by_cases hk : k < N
    · obtain ⟨Y,hY,h⟩ := hm k hk
      exact ⟨Y,hY,fun _ => h⟩
    · exact ⟨fun _ => 0, measurable_const,fun h => (hk h).elim⟩
  choose Y hY he using hrep
  have hsum : integralSum W δ N X =ᵐ[S.P] integralSum W δ N Y := by
    have ha : ∀ᵐ ω ∂S.P, ∀ k ∈ Finset.range N, X k ω = Y k ω :=
      (ae_ball_iff (Finset.range N).countable_toSet).mpr
        (fun k hk => he k (Finset.mem_range.mp hk))
    filter_upwards [ha] with ω hω
    exact Finset.sum_congr rfl fun k hk => by rw [hω k hk]
  obtain ⟨_,hi',hsq⟩ := integralSum_isometry hW hδ hT (fun k _ => hY k)
    (fun k hk => (memLp_congr_ae (he k hk)).mp (hi k hk))
  refine ⟨(memLp_congr_ae hsum).mpr hi', ?_⟩
  calc
    _ = (∫ ω, (integralSum W δ N Y ω)^2 ∂S.P) := integral_congr_ae (hsum.pow_const 2)
    _ = _ := by
      rw [hsq]
      apply Finset.sum_congr rfl
      intro k hk
      exact congrArg (fun a : ℝ => a * δ)
        (integral_congr_ae ((he k (Finset.mem_range.mp hk)).symm.pow_const 2))

end LSV.Identification
