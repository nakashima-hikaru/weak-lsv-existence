module

public import Lane_Identification.GridToSquare
public import LSV.GridCrossMoment
public import Lane_RateUI.Segments

@[expose] public section

/-!
# §6 and §8. The physical row cross-bracket on the final tape

No conditional density or conditional independence beyond the policy
construction is postulated. The terminal law is standardized only in the
estimate of the coupling error, not in the cross product.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open scoped ENNReal BoundedContinuousFunction unitInterval

namespace LSV.Identification

open Glue BernsteinGrid RateControl RateControl.Dyadic

variable {Z E H V A : Type*} [MeasurableSpace Z] [MeasurableSpace E] [MeasurableSpace H]
    [MeasurableSpace V] [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]
    [StandardBorelSpace V] [Nonempty V] {n k : ℕ} {δ : ℝ} {R : Reference}

/-- The terminal normal approximation is uniform over all the completed
chain rows. No rate-dependent threshold will be used. -/
def RowTolerance (n : ℕ) (δ : ℝ) : Prop :=
  ∀ {Ω : Type} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {K : I → Ω → ℝ} {ℱ : Filtration I m}
    (J : NormalStep.SmallJumps K ℱ P (NormalStep.cap 1 (n+1))),
    TerminalLaw.cost J.law < δ^2

lemma row_tolerance (hδ : 0 < δ) :
    ∀ᶠ n in atTop, RowTolerance n δ := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (NormalStep.grid_uniform.{0}
    (show (0:ℝ) < 1 from zero_lt_one) (pow_pos hδ 2))
  refine eventually_atTop.2 ⟨m,?_⟩
  intro n hn
  exact hm (n+1) (hn.trans (Nat.le_succ n))

lemma cutoff_pos (n : ℕ) : 0 < (degree n : ℝ)⁻¹ :=
  inv_pos.mpr (Nat.cast_pos.mpr (degree_pos n))

lemma cutoff_tends : Tendsto (fun n => (degree n : ℝ)⁻¹) atTop (𝓝 0) :=
  (tendsto_natCast_atTop_atTop.comp degree_tendsto).inv_tendsto_atTop

lemma cost_for_degree (L : Pieces R n) (i : Cell n) :
    (L.segment i).b - (L.segment i).s = mesh₁ n := by
  rw [L.right,L.left]
  exact Input.step_length i.isLt

lemma short_row (L : Pieces R n) (i : Cell n) :
    (L.segment i).s < (L.segment i).b :=
  sub_pos.mp ((cost_for_degree L i).symm ▸ Lag.mesh_pos zero_lt_one (n+1) : 
    0 < (L.segment i).b - (L.segment i).s)

lemma small_row_cost (hc : RowTolerance n δ) (L : Pieces R n) (i : Cell n)
    (r : Node (degree n) × Fin ((n+1)^2)) :
    TerminalLaw.cost ((L.segment i).standardized_row
      (short_row L i) r.2 r.1 (cutoff_pos n)).law < δ^2 := by
  have he : (degree n : ℝ)⁻¹ / √((degree n : ℝ)⁻¹ * ((L.segment i).b - (L.segment i).s)) =
      NormalStep.cap 1 (n+1) := by
    rw [cost_for_degree]
    simp only [NormalStep.cap,NormalStep.h,NormalStep.size,degree,one_div]
    rfl
  have h := (L.segment i).standardized_row (short_row L i) r.2 r.1 (cutoff_pos n)
  rw [he] at h
  exact hc h

omit [Fintype A] [MeasurableSingletonClass A] [StandardBorelSpace V] [Nonempty V] in
lemma policy_Z_known (p : Policy Z E H V A) (k : ℕ) :
    Measurable[p.past (k+1)] (p.Z k) := by
  obtain ⟨f,hf,he⟩ := p.schedule.known k (k+1) (Nat.lt_succ_self k)
  have hm : Measurable[p.past (k+1)] (p.schedule.history (k+1) ∘
      (Prod.fst : Space Z H V → _)) := measurable_fst.comp (comap_measurable (p.observed _))
  have h : p.Z k = f ∘ (p.schedule.history (k+1) ∘ Prod.fst) := funext fun _ => he _
  rw [h]
  exact hf.comp hm

variable {d r : ℕ} {D : Data d r} {N : Factor D} {M : Market D}
    {C : Input.Encoding N M} {hT : D.T = 1}

omit [Fintype A] [MeasurableSingletonClass A] [StandardBorelSpace V] [Nonempty V] in
lemma shock_eq_dep (p : Policy (Input.Trail d r) (Input.Trail d r) H V A)
    (he : p.schedule = C.schedule hT n) (i : ℕ) (ω) :
    segmentShock p (mesh₁ n) i ω =
      Input.dep D.ρ (boundary n (i+1)) ω.1 - Input.dep D.ρ (boundary n i) ω.1 := by
  unfold segmentShock Policy.Z
  rw [he]
  have hn : √(mesh₁ n) ≠ 0 := (Real.sqrt_pos.mpr (Lag.mesh_pos zero_lt_one (n+1))).ne'
  exact mul_div_cancel₀ _ hn

abbrev ChainPolicy (Z E H : Type*) [MeasurableSpace Z] [MeasurableSpace E]
    [MeasurableSpace H] (n : ℕ) :=
  Policy Z E H (Block.Segment (degree n)) (Node (degree n) × Fin ((n+1)^2))

variable (p : ChainPolicy Z E H n)

lemma row_error (hc : RowTolerance n δ) (L : Pieces R n) (i : Cell n)
    (hi : i.val < p.schedule.steps) (hp : p.family i = (L.segment i).rows (cutoff_pos n)) :
    Integrable (p.error i (mesh₁ n)) p.full ∧
      ∀ᵐ ω ∂p.full, p.full[p.error i (mesh₁ n) | p.past i] ω ≤ mesh₁ n*δ^2 := by
  let μ := fun a : Node (degree n) × Fin ((n+1)^2) =>
    ((L.segment i).standardized_row (short_row L i) a.2 a.1 (cutoff_pos n)).law
  have hm : ∀ a, MeasurePreserving (fun z => z / √(mesh₁ n))
      (terminal (p.family i) a : Measure ℝ) (μ a : Measure ℝ) := by
    intro a
    have h := (L.segment i).rows_standardized (short_row L i) a (cutoff_pos n)
    rw [hp, ← cost_for_degree L i]
    exact h
  obtain ⟨h1,h2⟩ := p.coupling hi (Lag.mesh_pos zero_lt_one (n+1)) hm
    (fun a => ((L.segment i).standardized_row (short_row L i) a.2 a.1 (cutoff_pos n)).second)
  refine ⟨h1,?_⟩
  filter_upwards [h2] with ω hω
  rw [hω]
  exact mul_le_mul_of_nonneg_left (small_row_cost hc L i _).le (Lag.mesh_pos zero_lt_one _).le

lemma row_cross (L : Pieces R n) (i : Cell n)
    (hi : i.val < p.schedule.steps) (hp : p.family i = (L.segment i).rows (cutoff_pos n))
    {Δ : Space Z H (Block.Segment (degree n)) → ℝ}
    {a : Space Z H (Block.Segment (degree n)) → ℝ → ℝ}
    (hm : ∀ᵐ ω ∂p.full, Δ ω =
      (L.segment i).Mrow (p.row i ω).2 (p.row i ω).1 (L.segment i).b (ω.2.2 i).1)
    (ha : ∀ᵐ ω ∂p.full, ∀ᵐ s ∂volume.restrict (Ioc (L.segment i).s (L.segment i).b),
      a ω s = (L.segment i).variance (p.row i ω).2 (p.row i ω).1 (ω.2.2 i).1 s) :
    p.full[Δ * p.increment i | p.past i] =ᵐ[p.full]
      p.full[fun ω => ∫ s in Ioc (node (mesh₁ n) i) (node (mesh₁ n) (i.val+1)),
        activeRoot (degree n : ℝ)⁻¹ (a ω s) | p.past i] := by
  refine segment_means p le_rfl hi
    (fun r => (L.segment i).crossTest r.2 r.1)
    (fun r => (L.segment i).rootTest r.2 r.1 (degree n:ℝ)⁻¹)
    (fun _ => (L.segment i).crossTest_meas _ _)
    (fun _ => (L.segment i).rootTest_meas _ _ (cutoff_pos n)) ?_ ?_ ?_ ?_ ?_
  · intro r
    rw [hp]
    exact (L.segment i).crossTest_int r.2 r.1 (cutoff_pos n)
  · intro r
    rw [hp]
    exact ((L.segment i).rows_cross r.2 r.1 (cutoff_pos n)).1
  · intro r
    rw [hp]
    exact ((L.segment i).rows_cross r.2 r.1 (cutoff_pos n)).2
  · filter_upwards [hm] with ω hω
    simp only [Pi.mul_apply,hω,Block.crossTest]
  · filter_upwards [ha] with ω hω
    have h1 : (L.segment i).s = node (mesh₁ n) i :=
      (L.left i).trans (boundary_val i.isLt.le)
    have h2 : (L.segment i).b = node (mesh₁ n) (i.val+1) :=
      (L.right i).trans (boundary_val i.isLt)
    rw [← h1,← h2]
    unfold Block.rootTest Block.rootSum
    apply integral_congr_ae
    filter_upwards [hω] with s hs
    rw [hs]
    rfl

end LSV.Identification
