module

public import LSV.GridEvaluation
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

/-!
# §7. Jointly Borel canonical coordinate for the grid path
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace LSV.GridStop

/-- Endpoint used by a right approximation at mesh 1/(n+1). -/
def upperPoint (n k : ℕ) : I :=
  ⟨min 1 (((k:ℝ)+1)/((n:ℝ)+1)), le_min zero_le_one (by positivity), min_le_left _ _⟩

def fromAbove (n : ℕ) (t : I) : I :=
  upperPoint n ⌊(t:ℝ) * ((n:ℝ)+1)⌋₊

lemma upper_lt (n : ℕ) (t : I) :
    (t:ℝ) < ((⌊(t:ℝ) * ((n:ℝ)+1)⌋₊:ℝ) + 1) / ((n:ℝ)+1) :=
  (lt_div_iff₀ (by positivity)).2 (Nat.lt_floor_add_one _)

lemma fromAbove_tendsto (t : I) : Tendsto (fun n ↦ fromAbove n t) atTop (𝓝 t) := by
  refine tendsto_subtype_rng.2 ?_
  have h : Tendsto (fun n : ℕ ↦ (t:ℝ) + 1 / ((n:ℝ)+1)) atTop (𝓝 (t:ℝ)) :=
    by simpa only [add_zero] using
      ((tendsto_const_nhds (x := (t:ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ ?_
  · exact fun n ↦ le_min t.property.2 (upper_lt n t).le
  · intro n
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    exact add_le_add_left (Nat.floor_le (mul_nonneg t.property.1 (by positivity))) _

lemma cadlag_fromAbove (x : SkorokhodD01) (t : I) :
    Tendsto (fun n ↦ x (fromAbove n t)) atTop (𝓝 (x t)) := by
  rcases (show t ≤ (1:I) from t.property.2).eq_or_lt with ht | ht
  · subst t
    have h (n : ℕ) : fromAbove n 1 = 1 :=
      Subtype.ext (min_eq_left (upper_lt n 1).le)
    simpa only [h] using (tendsto_const_nhds (x := x 1) (f := atTop (α := ℕ)))
  · apply (x.cadlag.tendsto_nhdsGT ht).comp
    exact tendsto_nhdsWithin_iff.2 ⟨fromAbove_tendsto t, Eventually.of_forall
      (fun n ↦ lt_min (show (t:ℝ) < 1 from ht) (upper_lt n t))⟩

theorem joint_eval_measurable : Measurable (fun p : SkorokhodD01 × I ↦ p.1 p.2) := by
  let F := fun n (p : SkorokhodD01 × I) ↦ p.1 (fromAbove n p.2)
  refine measurable_of_tendsto_metrizable (f := F) ?_
    (tendsto_pi_nhds.2 fun p ↦ cadlag_fromAbove p.1 p.2)
  intro n
  have hc : Measurable (fun p : SkorokhodD01 × ℕ ↦ p.1 (upperPoint n p.2)) :=
    measurable_from_prod_countable_left (fun k ↦ SkorokhodD01.measurable_eval (upperPoint n k))
  exact hc.comp (measurable_fst.prodMk
    ((measurable_snd.subtype_val.mul measurable_const).nat_floor))

end LSV.GridStop
