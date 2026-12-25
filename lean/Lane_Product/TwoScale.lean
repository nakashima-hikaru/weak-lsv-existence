module

public import Lane_Product.RowWeights
public import Lane_Product.CenteredLimit

@[expose] public section

/-!
# Two-scale convergence of conditional rows under uniform rate tails.

The base carrying the time and the original exogenous variables is
fixed. The larger probability spaces, fluxes and averaging operators
may all vary. No inverse moment of the conditional clock is imposed.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace LSV.ProductMeasure

variable {α B W : Type*} [MeasurableSpace α] [MeasurableSpace B] [MeasurableSpace W]
  {Λ μ : Measure α} {ρ : Measure B} {P : Measure W} {D : W → ℝ}
  {b : W → B} {z z' z₀ : B → ℝ}

theorem UnitRow.comp {z : B → ℝ} (hz : UnitRow z) (hb : Measurable b) :
    UnitRow (z ∘ b) :=
  ⟨hz.measurable.comp hb, fun x => hz.bound (b x)⟩

/-- Product of a rate and a difference: truncate the rate above K and
pull the other term back to the reference probability space. -/
theorem charge_transfer [IsFiniteMeasure P] (hb : MeasurePreserving b P ρ)
    (hd : Integrable D P) (hm : Measurable D)
    (hz : UnitRow z) (hz' : UnitRow z') {K : ℝ} (hK : 0 < K) :
    (∫ y, D y * |z (b y) - z' (b y)| ∂P) ≤
    K * (∫ x, |z x - z' x| ∂ρ) + ∫ y, if K < D y then D y else 0 ∂P := by
  · have hab := (hz.abs_sub hz').comp hb.measurable
    have htail : Integrable (fun y => if K < D y then D y else 0) P :=
      hd.indicator (measurableSet_lt measurable_const hm)
    have hmap : (∫ x, |z x - z' x| ∂ρ) =
        ∫ y, |z (b y) - z' (b y)| ∂P := by
      rw [← hb.map_eq]
      exact integral_map hb.measurable.aemeasurable (hz.abs_sub hz').measurable.aestronglyMeasurable
    rw [hmap, ← integral_const_mul]
    have ih : Integrable (fun y => K * |z (b y) - z' (b y)|) P :=
      hab.integrable.const_mul K
    rw [← integral_add ih htail]
    apply integral_mono (hab.mul_right hd) (ih.add htail)
    intro y
    have h₀ := abs_nonneg (z (b y) - z' (b y))
    have h₁ : |z (b y) - z' (b y)| ≤ 1 := (hab.bound y).2
    change D y * |z (b y) - z' (b y)| ≤ K * |z (b y) - z' (b y)| +
      if K < D y then D y else 0
    split
    · rename_i h
      have hsub := mul_le_mul_of_nonneg_left h₁ (hK.trans h).le
      linarith only [hsub,mul_nonneg hK.le h₀]
    · rename_i h
      rw [add_zero]
      exact mul_le_mul_of_nonneg_right (not_lt.mp h) h₀


/-- Small for all sufficiently fine n and then for all sufficiently
fine j, with a j threshold allowed to depend on n. -/
def TwoScale (Λ : Measure α) (R : ℕ → α → ℝ) (Rc : ℕ → ℕ → α → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ j in atTop,
    (∫ x, |R j x - Rc n j x| ∂Λ) ≤ ε

variable {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]

def RateTails (P : (j : ℕ) → Measure (Ω j)) (D : (j : ℕ) → Ω j → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ j,
    (∫ y, if K < D j y then D j y else 0 ∂P j) ≤ ε

theorem twoScale_transfer [IsFiniteMeasure ρ]
    {P : (j : ℕ) → Measure (Ω j)} [∀ j, IsFiniteMeasure (P j)]
    {A : (j : ℕ) → Averager α (Ω j)} {b : (j : ℕ) → Ω j → B}
    {D : (j : ℕ) → Ω j → ℝ} {H : α → ℝ} {Hj R : ℕ → α → ℝ}
    {Rc : ℕ → ℕ → α → ℝ} {zj zc : ℕ → B → ℝ}
    (hμ : Λ = μ.withDensity (fun x => ENNReal.ofReal (H x)))
    (hm : Measurable H) (hn : ∀ᵐ x ∂μ, 0 ≤ H x)
    (iH : Integrable H μ) (iHj : ∀ j, Integrable (Hj j) μ)
    (hH : Tendsto (fun j => ∫ x, |H x - Hj j x| ∂μ) atTop (𝓝 0))
    (hR : ∀ j, UnitRow (R j)) (hRc : ∀ n j, UnitRow (Rc n j))
    (hb : ∀ j, MeasurePreserving (b j) (P j) ρ)
    (iD : ∀ j, Integrable (D j) (P j)) (mD : ∀ j, Measurable (D j))
    (nD : ∀ j, ∀ᵐ y ∂P j, 0 ≤ D j y) (hT : RateTails P D)
    (hz : UnitRow z₀) (hzj : ∀ j, UnitRow (zj j)) (hzc : ∀ n, UnitRow (zc n))
    (hzjL : Tendsto (fun j => ∫ x, |zj j x - z₀ x| ∂ρ) atTop (𝓝 0))
    (hzcL : Tendsto (fun n => ∫ x, |zc n x - z₀ x| ∂ρ) atTop (𝓝 0))
    (ha : ∀ j, RepresentsRow μ (P j) (A j) (Hj j) (D j) (zj j ∘ b j) (R j))
    (hc : ∀ n, ∀ᶠ j in atTop,
      RepresentsRow μ (P j) (A j) (Hj j) (D j) (zc n ∘ b j) (Rc n j)) :
    TwoScale Λ R Rc := by
  intro ε he
  have hε : 0 < ε/4 := by positivity
  obtain ⟨K,hK,hcut⟩ := hT _ hε
  have hδ : 0 < ε/4/K := div_pos hε hK
  filter_upwards [hzcL.eventually (gt_mem_nhds hδ)] with n hn'
  filter_upwards [hH.eventually (gt_mem_nhds hε),hzjL.eventually (gt_mem_nhds hδ),
    hc n] with j hj hj' hrep
  have h₁ := row_transfer hμ hm hn iH (iHj j) (hR j) (hRc n j)
    ((hzj j).comp (hb j).measurable) ((hzc n).comp (hb j).measurable)
    (iD j) (nD j) (ha j) hrep
  have h₂ := charge_transfer (hb j) (iD j) (mD j) (hzj j) (hzc n) hK
  have h₃ : (∫ x, |zj j x - zc n x| ∂ρ) ≤
      (∫ x, |zj j x - z₀ x| ∂ρ) + ∫ x, |zc n x - z₀ x| ∂ρ := by
    have h₁' := ((hzj j).abs_sub hz).integrable (Λ := ρ)
    have h₂' := ((hzc n).abs_sub hz).integrable (Λ := ρ)
    rw [← integral_add h₁' h₂']
    apply integral_mono ((hzj j).abs_sub (hzc n)).integrable (h₁'.add h₂')
    intro x
    simpa only [Pi.add_apply,abs_sub_comm (z₀ x) (zc n x)] using
      abs_sub_le (zj j x) (z₀ x) (zc n x)
  have h₄ := mul_le_mul_of_nonneg_left h₃ hK.le
  have h₅ := (lt_div_iff₀' hK).mp hn'
  have h₆ := (lt_div_iff₀' hK).mp hj'
  simp only [Function.comp_apply] at h₁
  linarith only [h₁,h₂,h₄,h₅,h₆,hcut j,hj]

theorem coarseApprox_of_twoScale [IsFiniteMeasure Λ]
    {Rj Pj : ℕ → α → ℝ} {R : α → ℝ}
    {Rco Pco : ℕ → ℕ → α → ℝ} {rco : ℕ → α → ℝ}
    (hRj : ∀ j, UnitRow (Rj j)) (hPj : ∀ j, UnitRow (Pj j))
    (hR : UnitRow R) (hRc : ∀ n j, UnitRow (Rco n j))
    (hPc : ∀ n j, UnitRow (Pco n j)) (hrc : ∀ n, UnitRow (rco n))
    (hr : TwoScale Λ Rj Rco) (hp : TwoScale Λ Pj Pco)
    (hl : TwoScale Λ (fun _ => R) (fun n _ => rco n)) :
    CoarseApprox Λ Rj Pj R Rco Pco rco := by
  intro ε he
  have hε : 0 < ε/3 := by positivity
  obtain ⟨n,hn₁,hn₂,hn₃⟩ := ((hr _ hε).and ((hp _ hε).and (hl _ hε))).exists
  refine ⟨n,?_⟩
  filter_upwards [hn₁,hn₂,hn₃] with j h₁ h₂ h₃
  rw [rowError_integral (hRj j) (hRc n j) (hPj j) (hPc n j) hR (hrc n)]
  linarith only [h₁,h₂,h₃]

end LSV.ProductMeasure
