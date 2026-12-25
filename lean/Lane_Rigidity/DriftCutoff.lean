/-
§8, (driftCutoff). Uniform in j, joint in both cutoffs. The
interfaces take §7's genuine Means and RateUI hypotheses.
-/
module

public import Lane_Rigidity.CutoffLimit
public import Lane_Rigidity.CutoffEvents

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology unitInterval

namespace LSV.RateApprox
open RateControl Young GridStop

variable {Z : Type*} [MeasurableSpace Z] {Q : Measure Z}

/-- Keep the common base and its target on the retained subsequence. -/
def retained (S : Steps Q) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) : Steps Q where
  v := S.v
  step := fun j => S.step (φ j)
  measurable_v := S.measurable_v
  measurable_step := fun j => S.measurable_step (φ j)
  positive_v := S.positive_v
  positive_step := fun j => S.positive_step (φ j)
  step_int := fun j => S.step_int (φ j)
  section_int := fun j => S.section_int (φ j)
  target_int := S.target_int
  limit := S.limit.mono fun _ hx => hx.comp hφ

theorem law_of_means {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {v d A m : E → ℝ} (h : Means μ v d A m)
    (hv : Measurable v) (hp : ∀ x, 0 < v x)
    (hd : Measurable d) (hi : Integrable d μ) (hn : ∀ᵐ x ∂μ, 0 ≤ d x) :
    Law μ v d A m := by
  refine ⟨h.measurable_A,h.measurable_m,hv,hd,hi,?_⟩
  filter_upwards [h.positive_m,h.factor,hn] with x hm hx hz
  refine ⟨?_,hm,(hp x).le,hx⟩
  have hg : A x = d x / v x * m x := by
    rw [hx, mul_div_cancel_right₀ _ (hp _).ne',div_mul_cancel₀ _ hm.ne']
  rw [hg]
  exact mul_nonneg (div_nonneg hz (hp _).le) hm.le

variable [IsFiniteMeasure Q] {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
  {p : (i : ℕ) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (p i)]
  {B : (i : ℕ) → Ω i → Z} {d A m : (i : ℕ) → Ω i × ℝ → ℝ}

theorem uniform_cut (S : Steps Q)
    (hb : ∀ j, MeasurePreserving (B j) (p j) Q)
    (h : ∀ j, Means ((p j).prod dt₁) (stepAt S j (B j)) (d j) (A j) (m j))
    (hd : ∀ j, Measurable (d j)) (hi : ∀ j, Integrable (d j) ((p j).prod dt₁))
    (hn : ∀ j, ∀ᵐ x ∂(p j).prod dt₁, 0 ≤ d j x)
    (hui : RefUI p d) {e : ℝ} (he : 0 < e) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ j,
      cutError ((p j).prod dt₁) (stepAt S j (B j)) (d j) (A j) (m j) δ K ≤ e := by
  obtain ⟨M,hM,ht⟩ := hui (e/2) (half_pos he)
  obtain ⟨δ,K,hδ,hK,hb'⟩ := uniform_bad_sets S hb h (e := e/2/M) (by positivity)
  refine ⟨δ,K,hδ,hK,fun j => ?_⟩
  have hl := law_of_means (h j) (step_meas S j (hb j)) (step_pos S j _)
    (hd j) (hi j) (hn j)
  have ht' := (le_div_iff₀' hM).mp (hb' j)
  exact (cut_split hδ hK hM hl.ma hl.mm hl.mv hl.md hl.idrift hl.rows).trans
    ((add_le_add (ht j) ht').trans (by linarith : e/2 + e/2 ≤ e))

/-- Joint convergence: one choice of thresholds works for all finer
cutoffs, on the full prelimit sequence and the limiting source. -/
theorem driftCutoff (S : Steps Q)
    (hb : ∀ j, MeasurePreserving (B j) (p j) Q)
    (h : ∀ j, Means ((p j).prod dt₁) (stepAt S j (B j)) (d j) (A j) (m j))
    (hd : ∀ j, Measurable (d j)) (hi : ∀ j, Integrable (d j) ((p j).prod dt₁))
    (hn : ∀ j, ∀ᵐ x ∂(p j).prod dt₁, 0 ≤ d j x)
    (hui : RefUI p d)
    {E : Type*} [MeasurableSpace E] {μ : Measure E} {v D α g : E → ℝ}
    (hlim : Law μ v D α g)
    {e : ℝ} (he : 0 < e) :
    ∃ δ₀ K₀ : ℝ, 0 < δ₀ ∧ 0 < K₀ ∧
      ∀ δ K : ℝ, 0 < δ → δ ≤ δ₀ → K₀ ≤ K → ∀ j,
        cutError ((p j).prod dt₁) (stepAt S j (B j)) (d j) (A j) (m j) δ K
        + cutError μ v D α g δ K ≤ e := by
  obtain ⟨δ₁,K₁,hδ₁,hK₁,h₁⟩ := uniform_cut S hb h hd hi hn hui (half_pos he)
  obtain ⟨δ₂,K₂,hδ₂,hK₂,h₂⟩ := hlim.choose_cut (half_pos he)
  refine ⟨min δ₁ δ₂,max K₁ K₂,lt_min hδ₁ hδ₂,hK₁.trans_le (le_max_left _ _),?_⟩
  intro δ K hδ hδ' hK' j
  have hl := law_of_means (h j) (step_meas S j (hb j)) (step_pos S j _)
    (hd j) (hi j) (hn j)
  have ha := hl.cutError_mono hδ hK₁ (hδ'.trans (min_le_left _ _))
    ((le_max_left _ _).trans hK')
  have hb'' := hlim.cutError_mono hδ hK₂ (hδ'.trans (min_le_right _ _))
    ((le_max_right _ _).trans hK')
  exact (add_le_add (ha.trans (h₁ j)) (hb''.trans h₂)).trans (by linarith : e/2 + e/2 ≤ e)

theorem driftCutoff_dynamics
    {ℱ : (j : ℕ) → Filtration I (inferInstance : MeasurableSpace (Ω j))}
    {X : (j : ℕ) → Ω j → SkorokhodD01}
    (Dyn : ∀ j, Dynamics (p j) (ℱ j) (X j))
    (S : Steps Q) (hb : ∀ j, MeasurePreserving (B j) (p j) Q)
    (h : ∀ j, Means ((p j).prod dt₁) (stepAt S j (B j)) (Function.uncurry (Dyn j).d)
      (A j) (m j))
    (hui : RateUI Dyn)
    {E : Type*} [MeasurableSpace E] {μ : Measure E} {v D α g : E → ℝ}
    (hlim : Law μ v D α g)
    {e : ℝ} (he : 0 < e) :
    ∃ δ₀ K₀ : ℝ, 0 < δ₀ ∧ 0 < K₀ ∧
      ∀ δ K : ℝ, 0 < δ → δ ≤ δ₀ → K₀ ≤ K → ∀ j,
        cutError ((p j).prod dt₁) (stepAt S j (B j))
          (Function.uncurry (Dyn j).d) (A j) (m j) δ K + cutError μ v D α g δ K ≤ e :=
  driftCutoff S hb h (fun j => (Dyn j).measurable_d) (fun j => (Dyn j).integrable_d)
    (fun j => Eventually.of_forall fun x => (Dyn j).nonnegative x.1 x.2)
    (ui_of_rateUI Dyn hui) hlim he

end LSV.RateApprox
