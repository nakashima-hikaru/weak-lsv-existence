module

public import Lane_RateUI.Base
public import LSV.LagFinite
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

/-! §6, (steps), with the precise predictable (s,b] convention for integration.
The initial value and the fallback on a nonintegrable previous cell are 1.
The index n below corresponds to the paper's j = n + 1. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.Lag
open scoped Classical
namespace Dyadic

variable {Z : Type*} [MeasurableSpace Z] {Q : Measure Z}

abbrev mesh₁ (n : ℕ) := mesh 1 (n+1)
abbrev cell₁ (n k : ℕ) := B (mesh₁ n) k

def prev (n k : ℕ) (f : ℝ → ℝ) : ℝ :=
  if IntegrableOn f (cell₁ n k) then
    rounded n ((∫ t in cell₁ n k, f t) / mesh₁ n) else 1

def label (n : ℕ) (f : ℝ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => prev n k f

def approximate (n : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 + ∑ k ∈ Finset.range (2^(n+1)), if t ∈ cell₁ n k then label n f k - 1 else 0

lemma label_values (n k : ℕ) (f : ℝ → ℝ) : ∃ a : ℝ, label n f k = rounded n a := by
  cases k with
  | zero => exact ⟨1,(rounded_one n).symm⟩
  | succ k =>
    rw [label,prev]
    split
    · exact ⟨_,rfl⟩
    · exact ⟨1,(rounded_one n).symm⟩

lemma at_cell {n k : ℕ} {t : ℝ} (hk : k < 2^(n+1)) (ht : t ∈ cell₁ n k)
    (f : ℝ → ℝ) : approximate n f t = label n f k := by
  unfold approximate
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
  · simp [ht]
  · intro l _ hl
    have hd : t ∉ cell₁ n l := by
      have h := (mesh_pos (T:=1) zero_lt_one (n+1)).le
      rcases lt_or_gt_of_ne hl with hl | hl
      · exact fun h' => Set.disjoint_left.mp (separate h hl) h' ht
      · exact Set.disjoint_left.mp (separate h hl) ht
    simp [hd]

lemma values (n : ℕ) (f : ℝ → ℝ) (t : ℝ) : ∃ a : ℝ, approximate n f t = rounded n a := by
  by_cases he : ∃ k < 2^(n+1), t ∈ cell₁ n k
  · obtain ⟨k,hk,ht⟩ := he
    rw [at_cell hk ht]
    exact label_values _ _ _
  · refine ⟨1,?_⟩
    rw [rounded_one,approximate,Finset.sum_eq_zero,add_zero]
    intro k hk
    have h : t ∉ cell₁ n k := fun ht => he ⟨k,Finset.mem_range.mp hk,ht⟩
    simp [h]

lemma bounds (n : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    0 < approximate n f t ∧ approximate n f t ≤ size n := by
  obtain ⟨a,he⟩ := values n f t
  rw [he]
  exact ⟨rounded_pos n a,(rounded_mem n a).2⟩

lemma finite_values (n : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    ∃ i : Fin ((n+1)^2), approximate n f t = ((i.val:ℝ)+1)/size n := by
  obtain ⟨a,he⟩ := values n f t
  rw [he]
  exact rounded_finite n a

lemma agree {f : ℝ → ℝ} (hi : Integrable f dt₁) (n : ℕ) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) 1) : approximate n f t = Lag.approx 1 f n t := by
  have hm := (mesh_pos (T:=1) zero_lt_one (n+1)).le
  rw [← domain 1 (n+1)] at ht
  obtain ⟨k,hk,ht⟩ := cover hm _ ht
  rw [at_cell hk ht]
  cases k with
  | zero => exact (initial 1 f n ht).symm
  | succ k =>
    have hs : cell₁ n k ⊆ Ioc (0:ℝ) 1 := by
      rw [← domain 1 (n+1)]
      exact Lag.subset hm (lt_trans (Nat.lt_succ_self k) hk)
    have hh : IntegrableOn f (cell₁ n k) :=
      (show IntegrableOn f (Ioc 0 1) volume from hi).mono_set hs
    rw [label, prev, later zero_lt_one f hk ht]
    simp only [hh, ite_true]

lemma approx_L1 {f : ℝ → ℝ} (hi : Integrable f dt₁) (hp : ∀ᵐ x ∂dt₁, 0 < f x) :
    Tendsto (fun n => ∫ t, ‖approximate n f t - f t‖ ∂dt₁) atTop (𝓝 0) := by
  apply (Lag.approx_L1 zero_lt_one hi (hp.mono fun _ h => h.le)).congr'
  refine Eventually.of_forall fun n => integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [agree hi n ht]

lemma rounded_meas (n : ℕ) : Measurable (rounded n) := by
  have hm : Measurable (fun x : ℝ => ⌊size n * x⌋₊) :=
    (measurable_const.mul measurable_id).nat_floor
  exact (measurable_of_countable
    (fun k : ℕ => ((min ((n+1)^2) (max 1 k):ℕ):ℝ)/size n)).comp hm

lemma prev_meas {v : Z → ℝ → ℝ} (hv : Measurable (Function.uncurry v)) (n k : ℕ) :
    Measurable (fun z => prev n k (v z)) := by
  have hi := measurableSet_integrable (μ:=volume.restrict (cell₁ n k)) hv.stronglyMeasurable
  have hm := (hv.stronglyMeasurable.integral_prod_right
    (ν:=volume.restrict (cell₁ n k))).measurable
  exact Measurable.ite hi ((rounded_meas n).comp (hm.div_const _)) measurable_const

lemma label_meas {v : Z → ℝ → ℝ} (hv : Measurable (Function.uncurry v)) (n k : ℕ) :
    Measurable (fun z => label n (v z) k) := by
  cases k with
  | zero => exact measurable_const
  | succ k => exact prev_meas hv n k

lemma approximate_meas {v : Z → ℝ → ℝ} (hv : Measurable (Function.uncurry v)) (n : ℕ) :
    Measurable (Function.uncurry fun z => approximate n (v z)) := by
  unfold Function.uncurry approximate
  refine (measurable_const (a:=(1:ℝ))).add (Finset.measurable_sum
    (f := fun k (p : Z × ℝ) => if p.2 ∈ cell₁ n k then label n (v p.1) k - 1 else 0)
    (Finset.range (2^(n+1))) ?_)
  intro k _
  exact Measurable.ite ((measurable_B _ _).preimage measurable_snd)
    (((label_meas hv n k).comp measurable_fst).sub measurable_const) measurable_const

variable [IsFiniteMeasure Q]

/-- No joint first moment of v is assumed. -/
def steps (v : Z → ℝ → ℝ) (hv : Measurable (Function.uncurry v))
    (hp : ∀ᵐ z ∂Q.prod dt₁, 0 < v z.1 z.2) (hi : ∀ᵐ z ∂Q, Integrable (v z) dt₁) :
    Steps Q where
  v := v
  step n z := approximate n (v z)
  measurable_v := hv
  measurable_step := approximate_meas hv
  positive_v := hp
  positive_step n z t := (bounds n (v z) t).1
  step_int n := by
    apply (integrable_const (size n)).mono' (approximate_meas hv n).aestronglyMeasurable
    refine Eventually.of_forall fun p => ?_
    change ‖approximate n (v p.1) p.2‖ ≤ size n
    rw [Real.norm_of_nonneg (bounds n (v p.1) p.2).1.le]
    exact (bounds n (v p.1) p.2).2
  section_int n z := by
    have hm : Measurable (approximate n (v z)) :=
      (approximate_meas hv n).comp (measurable_const.prodMk measurable_id)
    apply (integrable_const (size n)).mono' hm.aestronglyMeasurable
    refine Eventually.of_forall fun t => ?_
    rw [Real.norm_of_nonneg (bounds n (v z) t).1.le]
    exact (bounds n (v z) t).2
  target_int := hi
  limit := by
    filter_upwards [hi,Measure.ae_ae_of_ae_prod hp] with z hi' hp'
    exact approx_L1 hi' hp'

end Dyadic
end LSV.RateControl
