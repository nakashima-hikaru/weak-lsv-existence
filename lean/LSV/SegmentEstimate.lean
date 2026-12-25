module

public import LSV.SegmentChain
public import LSV.NormalScale

@[expose] public section

/-! # §6. Uniform terminal coupling on the final law -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval
universe u
namespace LSV.Glue.Policy
open TerminalLaw NormalStep
variable {B E H S ι : Type*} [MeasurableSpace B] [MeasurableSpace E]
  [MeasurableSpace H] [MeasurableSpace S] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [Fintype ι] [StandardBorelSpace S] [Nonempty S]

/-- For the paper's meshes, one j-threshold works for every interval,
policy, and finite family of auxiliary segment laws. The laws can live
on a different space from the final path. The construction of the
auxiliary martingale from the jump rates is a separate step. -/
theorem terminal_coupling {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Policy B E H S ι) {n : ℕ}, n < p.schedule.steps →
      ∀ {Ω : Type u} {m : MeasurableSpace Ω} {P : ι → Measure Ω}
        [_hP : ∀ i, IsProbabilityMeasure (P i)]
        {K : ι → I → Ω → ℝ} {ℱ : ι → Filtration I m}
        (J : ∀ i, SmallJumps (K i) (ℱ i) (P i) (cap T j)),
      (∀ i, MeasurePreserving (fun z ↦ z / √(width T j))
        (terminal (p.family n) i : Measure ℝ) ((J i).law : Measure ℝ)) →
      Integrable (p.error n (width T j)) p.full ∧
      ∀ᵐ ω ∂p.full, p.full[p.error n (width T j) | p.past n] ω ≤ width T j * ε := by
  filter_upwards [grid_uniform.{u} hT hε] with j hj
  intro p n hn Ω m P hP K ℱ J hm
  obtain ⟨hI,hC⟩ := p.coupling hn (width_pos hT j) (μ := fun i ↦ (J i).law)
    hm (fun i ↦ (J i).second)
  refine ⟨hI,?_⟩
  filter_upwards [hC] with ω hω
  rw [hω]
  exact mul_le_mul_of_nonneg_left (hj (J _)).le (width_pos hT _).le

end LSV.Glue.Policy
