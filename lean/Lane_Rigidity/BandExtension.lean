/-
Section 4, conditional extension from continuous unit tests to Borel unit
tests. The only reference measure for approximation is the sum of the
two fixed marginals. There is no domination by a product measure.
-/
module

public import Lane_Rigidity.BandAlgebra

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LSV.Band
open Rigidity
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P Q : Kernel Ω α} [IsMarkovKernel P] [IsMarkovKernel Q] {f g : α → ℝ}

def read (P : Kernel Ω α) (f : α → ℝ) (o : Ω) := ∫ x, f x ∂P o

theorem UnitFn.read (hf : UnitFn f) (P : Kernel Ω α) [IsMarkovKernel P] :
    UnitFn (Band.read P f) :=
  ⟨(hf.meas.stronglyMeasurable.integral_kernel (κ := P)).measurable,
   fun o => hf.expect (P o)⟩

theorem UnitFn.error (hf : UnitFn f) (hg : UnitFn g) (p : Measure α)
    [IsProbabilityMeasure p] :
    |(∫ x, f x ∂p) - ∫ x, g x ∂p| ≤ ∫ x, ‖f x-g x‖ ∂p := by
  rw [← integral_sub (hf.integrable p) (hg.integrable p),← Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

theorem product_error {a b c d : ℝ} (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) :
    |a*b-c*d| ≤ |a-c| + |b-d| := by
  rw [show a*b-c*d = (a-c)*b + c*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (unit_abs hb))
    (mul_le_of_le_one_left (abs_nonneg _) (unit_abs hc))

theorem UnitFn.random_error (hf : UnitFn f) (hg : UnitFn g) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (P Q : Kernel Ω α) [IsMarkovKernel P] [IsMarkovKernel Q] :
    |box μ (Band.read P f) (Band.read Q f) - box μ (Band.read P g) (Band.read Q g)| ≤
      (∫ x, ‖f x-g x‖ ∂P ∘ₘ μ) + ∫ x, ‖f x-g x‖ ∂Q ∘ₘ μ := by
  have i := ((hf.read P).mul (hf.read Q)).integrable μ
  have j := ((hg.read P).mul (hg.read Q)).integrable μ
  have ip := mean_integral (μ := μ) (P := P) ((hf.integrable _).sub (hg.integrable _)).norm
  have iq := mean_integral (μ := μ) (P := Q) ((hf.integrable _).sub (hg.integrable _)).norm
  unfold box
  erw [← integral_sub i j, ← Real.norm_eq_abs, ip.2,iq.2,← integral_add ip.1 iq.1]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (i.sub j).norm (ip.1.add iq.1)
  intro o
  simp only [Pi.sub_apply,Pi.add_apply,Real.norm_eq_abs]
  exact (product_error (hf.expect (Q o)) (hg.expect (P o))).trans
    (add_le_add (hf.error hg (P o)) (hf.error hg (Q o)))

theorem transfer {a b c d e ε : ℝ} (hl : a - b ≤ e) (hr : -e ≤ c - d)
    (hd : e ≤ ε/2) (hj : b ≤ d) : a ≤ c + ε := by linarith

theorem extend [TopologicalSpace α] [PolishSpace α] [BorelSpace α]
    (h : ∀ g : α → ℝ, Continuous g → UnitFn g →
      box μ (read P g) (read Q g) ≤
        (∫ x, g x ∂P ∘ₘ μ) * (∫ x, g x ∂Q ∘ₘ μ))
    (hf : UnitFn f) :
    box μ (read P f) (read Q f) ≤ (∫ x, f x ∂P ∘ₘ μ) * (∫ x, f x ∂Q ∘ₘ μ) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let p := P ∘ₘ μ
  let q := Q ∘ₘ μ
  have hi := hf.integrable (p+q)
  obtain ⟨u,hu,hui⟩ := hi.exists_boundedContinuous_integral_sub_le (show 0 < ε/2 by positivity)
  let g := fun x => max 0 (min 1 (u x))
  have hc : Continuous g := continuous_const.max (continuous_const.min u.continuous)
  have hg : UnitFn g := ⟨hc.measurable,fun x => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩⟩
  have hd : (∫ x, ‖f x-g x‖ ∂(p+q)) ≤ ε/2 :=
    (integral_mono (hi.sub (hg.integrable _)).norm (hi.sub hui).norm
      (fun x => clamp_unit (hf.bounds x) _)).trans hu
  erw [integral_add_measure ((hf.integrable p).sub (hg.integrable p)).norm
    ((hf.integrable q).sub (hg.integrable q)).norm] at hd
  have hl := (abs_le.mp (hf.random_error hg μ P Q)).2
  have hr := (abs_le.mp ((product_error (hf.expect q) (hg.expect p)).trans
    (add_le_add (hf.error hg p) (hf.error hg q)))).1
  have hj := h g hc hg
  unfold p q at hd hr
  exact transfer hl hr hd hj

end LSV.Band
