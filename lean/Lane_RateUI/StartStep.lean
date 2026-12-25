module

public import Lane_RateUI.FeedLabel

@[expose] public section

/-! The two endpoint conventions in §6. `paper` is the literal [s,b)
process, with the last value at one. `feed` is the predictable (s,b]
version. They are equal for dt-integrals, not asserted equal at the
initial points of the segments. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.Lag

namespace Dyadic

def start (n : ℕ) (t : I) := min (index n t) (2^(n+1)-1)

lemma start_lt (n : ℕ) (t : I) : start n t < 2^(n+1) := by
  have hp : 0 < (2:ℕ)^(n+1) := by positivity
  exact (min_le_right _ _).trans_lt (Nat.sub_lt hp one_pos)

lemma start_le (n : ℕ) (t : I) : boundary n (start n t) ≤ t :=
  (Input.time_order n (min_le_left _ _)).trans (delayed_le n t)

lemma boundary_last (n : ℕ) : boundary n (2^(n+1)) = 1 := by
  apply Subtype.ext
  rw [boundary_val (le_refl _),mesh₁,mesh]
  change ((2^(n+1):ℕ):ℝ)*(1/(2:ℝ)^(n+1)) = 1
  push_cast
  field_simp

lemma start_at (n : ℕ) {k : ℕ} (hk : k < 2^(n+1))
    {t : I} (ht : t ∈ Ico (boundary n k) (boundary n (k+1))) : start n t = k := by
  have h1 : ((k:ℝ) * mesh₁ n) ≤ t := by rw [← boundary_val hk.le];exact ht.1
  have h2 : (t:ℝ) < ((k:ℝ)+1) * mesh₁ n := by
    rw [←Nat.cast_add_one,←boundary_val hk]
    exact ht.2
  have hp : 0 < mesh₁ n := mesh_pos zero_lt_one _
  have ha : k ≤ index n t := Nat.le_floor ((le_div_iff₀ hp).2 h1)
  have hb : index n t < k+1 := by
    have h : (t:ℝ) / mesh₁ n < ((k+1:ℕ):ℝ) := by
      rw [Nat.cast_succ]
      exact (div_lt_iff₀ hp).2 h2
    exact (Nat.floor_lt (div_nonneg t.property.1 hp.le)).2 h
  unfold start
  omega

lemma start_end (n : ℕ) : start n 1 = 2^(n+1)-1 := by
  have he : index n 1 = 2^(n+1) := by
    unfold index mesh₁ mesh
    change ⌊(1:ℝ) / (1/(2:ℝ)^(n+1))⌋₊ = _
    simp only [one_div,inv_inv]
    exact_mod_cast Nat.floor_natCast (R:=ℝ) (2^(n+1))
  rw [start,he,min_eq_right (Nat.sub_le _ _)]

lemma start_meas (n : ℕ) : Measurable (start n) := by
  have hm : Measurable (index n) :=
    (measurable_subtype_coe.div_const (mesh₁ n)).nat_floor
  exact hm.min measurable_const

def paper (n : ℕ) (f : ℝ → ℝ) (t : ℝ) := label n f (start n (time t))

lemma paper_at {n k : ℕ} (hk : k < 2^(n+1)) {t : I}
    (ht : t ∈ Ico (boundary n k) (boundary n (k+1))) (f : ℝ → ℝ) :
    paper n f t = label n f k := by
  rw [paper,time_coe,start_at n hk ht]

lemma paper_end (n : ℕ) (f : ℝ → ℝ) : paper n f 1 = label n f (2^(n+1)-1) := by
  rw [paper,show time 1 = 1 from time_coe 1,start_end]

lemma paper_eq_pred (n : ℕ) :
    ∀ᵐ t ∂dt₁, ∀ f, paper n f t = approximate n f t := by
  let E : Set ℝ := Set.range (fun k => (boundary n k : ℝ))
  have hn : ∀ᵐ t ∂dt₁, t ∉ E := by
    apply ae_restrict_of_ae
    simpa only [ae_iff,not_not,ofPred_mem_eq,E] using (Set.countable_range
      (fun k => (boundary n k : ℝ))).measure_zero (volume : Measure ℝ)
  filter_upwards [hn,ae_restrict_mem measurableSet_Ioc] with t ht hi
  let x : I := ⟨t,hi.1.le,hi.2⟩
  obtain ⟨k,hk,h⟩ := existing n (show 0 < x from hi.1)
  obtain ⟨hl,hu⟩ := (cell_iff hk x).mpr h
  have hu' : x < boundary n (k+1) := lt_of_le_of_ne hu fun he =>
    ht ⟨k+1,congrArg Subtype.val he.symm⟩
  intro f
  exact (paper_at (t:=x) hk ⟨hl.le,hu'⟩ f).trans (at_cell hk h f).symm

lemma paper_L1 {f : ℝ → ℝ} (hi : Integrable f dt₁) (hp : ∀ᵐ t ∂dt₁, 0 < f t) :
    Tendsto (fun n => ∫ t, ‖paper n f t - f t‖ ∂dt₁) atTop (𝓝 0) := by
  apply (approx_L1 hi hp).congr'
  refine Eventually.of_forall fun n => integral_congr_ae ?_
  filter_upwards [paper_eq_pred n] with t ht
  rw [ht]

variable {Ω : Type*} {m : MeasurableSpace Ω} {v : Ω → ℝ → ℝ} {ℱ : Filtration I m}

lemma paper_meas (hv : Measurable (Function.uncurry v)) (n : ℕ) :
    Measurable (Function.uncurry fun z => paper n (v z)) := by
  have h : Measurable (fun p : ℕ × Ω => label n (v p.2) p.1) :=
    measurable_from_prod_countable_right (fun k => label_meas hv n k)
  exact h.comp (((start_meas n).comp (time_meas.comp measurable_snd)).prodMk measurable_fst)

lemma paper_adapted {n : ℕ} (hv : History ℱ v n) (t : I) :
    Measurable[ℱ t] (fun ω => paper n (v ω) t) := by
  simp only [paper,time_coe]
  exact (label_known hv (start_lt n t)).mono (ℱ.mono (start_le n t)) le_rfl

end Dyadic

open LSV.Statement
open LSV.RateControl.Dyadic
namespace Input
namespace Feed

variable {d r : ℕ} {D : Data d r} {N : Factor D} {M : Market D}
  {C : Encoding N M} (V : Feed C)

lemma actual_paper (hT : D.T = 1) {n k : ℕ} (hk : k < 2^(n+1))
    {t : I} (ht : t ∈ Ico (boundary n k) (boundary n (k+1))) (z : Trail d r) :
    labels n (V.label n k ((C.schedule hT n).history k z)) = paper n (V.v z) t := by
  rw [V.actual hT hk,paper_at hk ht]

lemma actual_end (hT : D.T = 1) (n : ℕ) (z : Trail d r) :
    labels n (V.label n (2^(n+1)-1) ((C.schedule hT n).history (2^(n+1)-1) z)) =
      paper n (V.v z) 1 := by
  rw [V.actual hT (Nat.sub_lt (by positivity) one_pos),paper_end]

theorem paper_ae (n : ℕ) :
    (Function.uncurry fun z => paper n (V.v z)) =ᵐ[(C.Q : Measure (Trail d r)).prod dt₁]
      Function.uncurry (V.sequence.step n) := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (paper_eq_pred n)] with p hp
  exact hp (V.v p.1)

def original : Steps (C.Q : Measure (Trail d r)) where
  v := V.v
  step n z := paper n (V.v z)
  measurable_v := V.known
  measurable_step := paper_meas V.known
  positive_v := V.pos
  positive_step n z t := by
    obtain ⟨a,h⟩ := label_values n (start n (time t)) (V.v z)
    rw [paper,h]
    exact rounded_pos n a
  step_int n := (V.sequence.step_int n).congr (V.paper_ae n).symm
  section_int n z := (V.sequence.section_int n z).congr
    ((paper_eq_pred n).mono (fun _ h => (h (V.v z)).symm))
  target_int := V.finite
  limit := V.finite.mono (fun _ h => paper_L1 h (Eventually.of_forall (fun _ =>
    weight_pos _ _ _ _)))

end Feed
end Input
end LSV.RateControl
