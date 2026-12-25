module

public import Lane_RateUI.TimeMesh
public import Mathlib.Probability.Process.Predictable

@[expose] public section

/-! Predictability for the preceding-cell approximation, and for the
left-limit modification of any adapted real càdlàg process. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.Lag
open scoped Classical
namespace Dyadic

variable {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration I m}

lemma predict_time (ℱ : Filtration I m) :
    Measurable[ℱ.predictable] (Prod.fst : I × Ω → I) := by
  apply measurable_of_Ioi
  intro i
  have h := measurableSet_predictable_Ioi_prod (𝓕:=ℱ) (i:=i)
    (MeasurableSet.univ (α:=Ω))
  convert h using 1
  ext x
  simp only [mem_preimage,mem_prod,mem_univ,and_true]

lemma mask {s : Set I} {i : I} [DecidablePred (· ∈ s)] {F : Ω → ℝ}
    (h : ∀ A, MeasurableSet[ℱ i] A → MeasurableSet[ℱ.predictable] (s ×ˢ A))
    (hF : Measurable[ℱ i] F) :
    Measurable[ℱ.predictable] (fun p : I × Ω => if p.1 ∈ s then F p.2 else 0) := by
  intro u hu
  by_cases h0 : (0:ℝ) ∈ u
  · convert (h _ (hF hu.compl)).compl using 1
    ext p
    by_cases hp : p.1 ∈ s <;> simp [hp,h0]
  · convert h _ (hF hu) using 1
    ext p
    by_cases hp : p.1 ∈ s <;> simp [hp,h0]

lemma on_cell {n k : ℕ} (hk : k < 2^(n+1)) {F : Ω → ℝ}
    (hF : Measurable[ℱ (boundary n k)] F) :
    Measurable[ℱ.predictable] (fun p : I × Ω =>
      if (p.1:ℝ) ∈ cell₁ n k then F p.2 else 0) := by
  let s : Set I := {t | (t:ℝ) ∈ cell₁ n k}
  have h (A) (hA : MeasurableSet[ℱ (boundary n k)] A) :
      MeasurableSet[ℱ.predictable] (s ×ˢ A) := by
    have he : s = Ioc (boundary n k) (boundary n (k+1)) :=
      Set.ext (fun t => (cell_iff hk t).symm)
    rw [he]
    exact measurableSet_predictable_Ioc_prod _ _ hA
  exact mask (s:=s) (i:=boundary n k) h hF

/-- Knowledge of each previous cell in the filtration at its right endpoint.
The values of the measurable extension outside that cell do not matter. -/
def History (ℱ : Filtration I m) (v : Ω → ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ k, k+1 < 2^(n+1) → ∃ g : Ω → ℝ → ℝ,
    @Measurable (Ω × ℝ) ℝ ((ℱ (boundary n (k+1))).prod inferInstance) _
      (Function.uncurry g) ∧ ∀ ω, EqOn (v ω) (g ω) (cell₁ n k)

variable {v : Ω → ℝ → ℝ} {n : ℕ}

lemma label_known (hv : History ℱ v n) {k : ℕ} (hk : k < 2^(n+1)) :
    Measurable[ℱ (boundary n k)] (fun ω => label n (v ω) k) := by
  cases k with
  | zero => exact measurable_const
  | succ k =>
    obtain ⟨g,hg,he⟩ := hv k hk
    have h : (fun ω => label n (v ω) (k+1)) = fun ω => prev n k (g ω) := by
      funext ω
      have ht : v ω =ᵐ[volume.restrict (cell₁ n k)] g ω :=
        (ae_restrict_mem (measurable_B _ _)).mono (fun _ h => he ω h)
      rw [label, prev, prev, integrableOn_congr_fun_ae ht, integral_congr_ae ht]
    rw [h]
    exact @prev_meas Ω (ℱ (boundary n (k+1))) g hg n k

theorem approximate_predictable (hv : History ℱ v n) :
    IsStronglyPredictable ℱ (fun t ω => approximate n (v ω) t) := by
  apply Measurable.stronglyMeasurable
  let : MeasurableSpace (I × Ω) := ℱ.predictable
  unfold Function.uncurry approximate
  refine measurable_const.add (Finset.measurable_sum
    (f:=fun k (p : I × Ω) =>
      if (p.1:ℝ) ∈ cell₁ n k then label n (v p.2) k - 1 else 0)
    (Finset.range (2^(n+1))) ?_)
  intro k hk
  have h := Finset.mem_range.mp hk
  exact on_cell h ((label_known hv h).sub measurable_const)

lemma previous_sample {X : I → Ω → ℝ} (ha : ∀ t, Measurable[ℱ t] (X t))
    (n : ℕ) : Measurable[ℱ.predictable] (fun p : I × Ω => X (previous n p.1) p.2) := by
  let : MeasurableSpace (I × Ω) := ℱ.predictable
  let F (k : ℕ) (p : I × Ω) :=
    if (p.1:ℝ) ∈ cell₁ n k then X (boundary n k) p.2 else 0
  have hF : Measurable fun p => ∑ k ∈ Finset.range (2^(n+1)), F k p :=
    Finset.measurable_sum _ fun k hk => on_cell (Finset.mem_range.mp hk) (ha _)
  have h0 : Measurable (fun p : I × Ω => if p.1 ∈ ({⊥} : Set I) then X ⊥ p.2 else 0) :=
    mask (i:=⊥) (fun _ h => measurableSet_predictable_singleton_bot_prod h) (ha _)
  convert h0.add hF using 1
  funext p
  dsimp only [Pi.add_apply]
  rcases eq_or_lt_of_le (show 0 ≤ p.1 from bot_le) with h|h
  · have h' : p.1 = ⊥ := h.symm
    rw [ite_eq_left (show p.1 ∈ ({⊥} : Set I) from h'),← h,previous_zero]
    symm
    rw [Finset.sum_eq_zero,add_zero]
    · rfl
    · intro k _
      have hh : (p.1:ℝ) ∉ cell₁ n k := by
        rw [← h]
        exact fun he => not_lt_of_ge
          (mul_nonneg (Nat.cast_nonneg k) (mesh_pos (T:=1) zero_lt_one (n+1)).le) he.1
      simp [F,hh]
  · obtain ⟨k,hk,hp⟩ := existing n h
    have he : p.1 ∉ ({⊥} : Set I) := ne_of_gt h
    rw [previous_eq hp,ite_eq_right he,zero_add,Finset.sum_eq_single_of_mem k
      (Finset.mem_range.mpr hk)]
    · simp [F,hp]
    · intro j _ hj
      exact ite_eq_right (fun he => hj (unique he hp))

theorem left_predictable {X : I → Ω → ℝ} (ha : ∀ t, Measurable[ℱ t] (X t))
    (hc : ∀ ω, IsCadlag (fun t => X t ω)) :
    IsStronglyPredictable ℱ (fun t ω => Function.leftLim (fun u => X u ω) t) := by
  apply Measurable.stronglyMeasurable
  let : MeasurableSpace (I × Ω) := ℱ.predictable
  apply measurable_of_tendsto_metrizable (previous_sample ha)
  apply tendsto_pi_nhds.2
  intro p
  change Tendsto (fun n => X (previous n p.1) p.2) atTop
    (𝓝 (Function.leftLim (fun u => X u p.2) p.1))
  rcases eq_or_lt_of_le (show 0 ≤ p.1 from bot_le) with h|h
  · rw [← h,leftLim_eq_of_isBot (show IsBot (0:I) from isBot_bot)]
    simp only [previous_zero]
    exact tendsto_const_nhds
  exact ((hc p.2).tendsto_nhdsLT_leftLim p.1).comp (previous_strict_limit h)

end Dyadic
end LSV.RateControl
