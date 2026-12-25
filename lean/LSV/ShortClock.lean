module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# §7. Positive rates restricted to a short random interval

Pointwise in the sample, before taking the expectation. Time has been
rescaled to [0,1] and the original horizon is absorbed in each rate.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal unitInterval

namespace LSV.GridStop

def clock (f : ℝ → ℝ) (s : I) := ∫ t in Ioc 0 (s : ℝ), f t

def rateTail (f : ℝ → ℝ) (K : ℝ) :=
  ∫ t in Ioc (0 : ℝ) 1, if K < f t then f t else 0

variable {d a : ℝ → ℝ} {s r : I}

lemma clock_sub (hsr : s ≤ r) (hd : IntegrableOn d (Ioc 0 1)) :
    clock d r - clock d s = ∫ t in Ioc (s : ℝ) (r : ℝ), d t := by
  have h₁ := hd.mono_set (Ioc_subset_Ioc_right s.property.2)
  have h₂ := hd.mono_set (Ioc_subset_Ioc s.property.1 r.property.2)
  unfold clock
  rw [← Ioc_union_Ioc_eq_Ioc s.property.1 (show (s:ℝ) ≤ (r:ℝ) from hsr),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h₁ h₂,
      add_sub_cancel_left]

lemma clock_nonneg (hsr : s ≤ r) (hd : IntegrableOn d (Ioc 0 1))
    (h0 : ∀ t, 0 ≤ d t) : 0 ≤ clock d r - clock d s := by
  rw [clock_sub hsr hd]
  exact integral_nonneg h0

lemma bracket_clock (hsr : s ≤ r) (hd : IntegrableOn d (Ioc 0 1))
    (ha : IntegrableOn a (Ioc 0 1)) (h2 : ∀ t, a t ≤ 2 * d t) :
    clock a r - clock a s ≤ 2 * (clock d r - clock d s) := by
  rw [clock_sub hsr ha, clock_sub hsr hd, ← integral_const_mul]
  exact integral_mono (ha.mono_set (Ioc_subset_Ioc s.property.1 r.property.2))
    ((hd.mono_set (Ioc_subset_Ioc s.property.1 r.property.2)).const_mul _) h2

lemma tail_integrable (hd : IntegrableOn d (Ioc 0 1)) (hm : Measurable d) (K : ℝ) :
    IntegrableOn (fun t ↦ if K < d t then d t else 0) (Ioc 0 1) := by
  exact Integrable.indicator hd (measurableSet_lt measurable_const hm)

lemma short_clock (hsr : s ≤ r) (hd : IntegrableOn d (Ioc 0 1))
    (hm : Measurable d) (h0 : ∀ t, 0 ≤ d t) {K : ℝ} (hk : 0 ≤ K) :
    clock d r - clock d s ≤ K * ((r:ℝ) - (s:ℝ)) + rateTail d K := by
  rw [clock_sub hsr hd]
  let f : ℝ → ℝ := fun t ↦ if K < d t then d t else 0
  have hf : IntegrableOn f (Ioc 0 1) := tail_integrable hd hm K
  have hf0 : ∀ t, 0 ≤ f t := by
    intro t
    unfold f
    split <;> simp [h0]
  have hs := Ioc_subset_Ioc s.property.1 r.property.2
  have hf' := hf.mono_set hs
  have hK : IntegrableOn (fun _ ↦ K) (Ioc (s:ℝ) (r:ℝ)) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  calc
    _ ≤ ∫ t in Ioc (s:ℝ) (r:ℝ), K + f t := by
      refine integral_mono (hd.mono_set hs) (hK.add hf') ?_
      intro t
      change d t ≤ K + f t
      unfold f
      split <;> linarith
    _ ≤ _ := by
      rw [integral_add hK hf', setIntegral_const, smul_eq_mul,
          Real.volume_real_Ioc_of_le (show (s:ℝ) ≤ (r:ℝ) from hsr), mul_comm]
      exact add_le_add_right
        (setIntegral_mono_set hf (Eventually.of_forall hf0) (Eventually.of_forall hs)) _

end LSV.GridStop
