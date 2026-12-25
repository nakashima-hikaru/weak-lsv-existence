module

public import TauCeti.Probability.Distributions.Poisson.SizeBias
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

/-! # Sections 5–6. Finite samples of clock arrows.
A sample stores its count and an iid list padded after that count.  Neither
the padding nor the order in which arrows happened to be sampled belongs
to the observed history.  The intensity is an arbitrary finite measure,
including zero, and is not required to have a bounded time density. -/
noncomputable section
namespace LSV.Arrows

abbrev Sample (E : Type) := ℕ × (ℕ → E)
variable {E M : Type}

def total [AddCommMonoid M] (ω : Sample E) (f : E → M) : M :=
  ∑ i : Fin ω.1, f (ω.2 i.val)

/-- Equality of all finite sums supported on the observed region. -/
def Agree (p : E → Prop) (ω η : Sample E) : Prop :=
  ∀ (A : Type) [AddCommMonoid A] (f : E → A), (∀ e, ¬p e → f e = 0) →
    total ω f = total η f

theorem Agree.mono {p q : E → Prop} {ω η : Sample E}
    (h : Agree p ω η) (hqp : ∀ e, q e → p e) : Agree q ω η :=
  fun A _ f hf ↦ h A f (fun e he ↦ hf e (mt (hqp e) he))

/-- Reward depends on the current arrow and strictly earlier arrows only. -/
def Causal (τ : E → ℝ) (G : E → Sample E → M) : Prop :=
  ∀ e ω η, Agree (fun a ↦ τ a < τ e) ω η → G e ω = G e η

variable [MeasurableSpace E]

theorem measurable_total [AddCommMonoid M] [MeasurableSpace M] [MeasurableAdd₂ M]
    {Z : Type} [MeasurableSpace Z] {ω : Z → Sample E} (hω : Measurable ω)
    {G : Z → E → M} (hG : Measurable (Function.uncurry G)) :
    Measurable (fun z ↦ total (ω z) (G z)) := by
  have h : Measurable (fun p : ℕ × (Z × (ℕ → E)) ↦
      ∑ i : Fin p.1, G p.2.1 (p.2.2 i.val)) := by
    apply measurable_from_prod_countable_right
    intro n
    change Measurable (fun y : Z × (ℕ → E) ↦ ∑ i : Fin n, G y.1 (y.2 i.val))
    apply Finset.measurable_fun_sum
    intro i _
    exact hG.comp (measurable_fst.prodMk ((measurable_pi_apply i.val).comp measurable_snd))
  exact h.comp (hω.fst.prodMk (measurable_id.prodMk hω.snd))

variable [Nonempty E]

def fill (n : ℕ) (x : Fin n → E) : Sample E :=
  (n, fun j ↦ if hj : j < n then x ⟨j,hj⟩ else Classical.arbitrary E)

theorem measurable_fill (n : ℕ) : Measurable (fill (E := E) n) := by
  apply measurable_const.prodMk
  apply Measurable.of_eval
  intro i
  by_cases hi : i < n
  · simpa only [dite_eq_left hi] using (measurable_pi_apply (⟨i,hi⟩ : Fin n) :
      Measurable (fun x : Fin n → E ↦ x ⟨i,hi⟩))
  · simp only [dite_eq_right hi]; exact measurable_const

omit [MeasurableSpace E] in
@[simp] theorem total_fill [AddCommMonoid M] {n : ℕ} (x : Fin n → E) (f : E → M) :
    total (fill n x) f = ∑ i, f (x i) := by
  unfold total
  apply Finset.sum_congr rfl
  intro i _
  change f (if h : i.val < n then x ⟨i.val,h⟩ else Classical.arbitrary E) = f (x i)
  rw [dite_eq_left (show i.val < n from i.isLt)]
  rfl

omit [MeasurableSpace E] in
theorem agree_erase {n : ℕ} (x : Fin (n+1) → E) (i : Fin (n+1))
    {p : E → Prop} (h : ¬p (x i)) :
    Agree p (fill (n+1) x) (fill n (i.removeNth x)) := by
  intro A _ f hf
  rw [total_fill, total_fill, Fin.sum_univ_succAbove (fun i ↦ f (x i)) i, hf _ h, zero_add]
  rfl

def rate (Λ : Measure E) : ℝ≥0 := (Λ univ).toNNReal

def location (Λ : Measure E) : Measure E :=
  if Λ univ = 0 then Measure.dirac (Classical.arbitrary E) else (Λ univ)⁻¹ • Λ

variable (Λ : Measure E) [IsFiniteMeasure Λ]

instance location_prob : IsProbabilityMeasure (location Λ) where
  measure_univ := by
    unfold location
    split_ifs with hz
    · simp
    · rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hz (measure_ne_top Λ univ)]

theorem scaled_location : (rate Λ : ℝ≥0∞) • location Λ = Λ := by
  unfold rate location
  rw [ENNReal.coe_toNNReal (measure_ne_top Λ univ)]
  split_ifs with hz
  · rw [hz,zero_smul]; exact (Measure.measure_univ_eq_zero.mp hz).symm
  · rw [smul_smul, ENNReal.mul_inv_cancel hz (measure_ne_top Λ univ), one_smul]

abbrev iid (Q : Measure E) (n : ℕ) := Measure.pi (fun _ : Fin n ↦ Q)

def sample (Λ : Measure E) : Measure (Sample E) :=
  (poissonMeasure (rate Λ)).bind fun n ↦ (iid (location Λ) n).map (fill n)

instance sample_prob : IsProbabilityMeasure (sample Λ) where
  measure_univ := by
    unfold sample
    rw [Measure.bind_apply MeasurableSet.univ (Measurable.of_discrete.aemeasurable)]
    simp [Measure.map_apply (measurable_fill _) MeasurableSet.univ, iid]

omit [IsFiniteMeasure Λ] in
theorem sample_integral {F : Sample E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂sample Λ =
      ∫⁻ n : ℕ, ∫⁻ x, F (fill n x) ∂iid (location Λ) n ∂poissonMeasure (rate Λ) := by
  unfold sample
  rw [Measure.lintegral_bind Measurable.of_discrete.aemeasurable hF.aemeasurable]
  exact lintegral_congr (fun n ↦ lintegral_map hF (measurable_fill n))

end LSV.Arrows
