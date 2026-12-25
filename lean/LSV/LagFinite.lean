/-
Section 6. Positive finite-valued time discretization with the
initial interval set to 1. Index j = n+1. Mesh endpoints use a dt-a.e. representative. Its L¹ error tends to zero path by path.
-/
module

public import LSV.Round
public import LSV.LagConvergence

@[expose] public section

noncomputable section
open MeasureTheory Filter Set LSV.Statement
open scoped Topology ENNReal Classical

namespace LSV.Lag

def approx (T : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ B (mesh T (n+1)) 0 then 1 else rounded n (lag T f (n+1) x)

theorem initial (T : ℝ) (f : ℝ → ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ B (mesh T (n+1)) 0) :
    approx T f n x = 1 := ite_eq_left hx

theorem later {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) {n k : ℕ} {x : ℝ}
    (hk : k+1 < 2^(n+1)) (hx : x ∈ B (mesh T (n+1)) (k+1)) :
    approx T f n x = rounded n ((∫ y in B (mesh T (n+1)) k, f y)/mesh T (n+1)) := by
  have h := (mesh_pos hT (n+1)).le
  have hh : x ∉ B (mesh T (n+1)) 0 := fun hx' =>
    Set.disjoint_left.mp (separate h (Nat.succ_pos k)) hx' hx
  rw [approx,ite_eq_right hh,lag,step_eq h hk hx,average_succ]

theorem approx_pos (T : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : 0 < approx T f n x := by
  unfold approx
  split
  · exact zero_lt_one
  · exact rounded_pos n _

theorem finite_values (T : ℝ) (n : ℕ) :
    ∃ s : Set ℝ, s.Finite ∧ s ⊆ Ioi 0 ∧ ∀ f x, approx T f n x ∈ s := by
  let g : Fin ((n+1)^2) → ℝ := fun i => ((i.val:ℝ)+1)/size n
  refine ⟨range g,Set.finite_range g,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    change 0 < ((i.val:ℝ)+1)/size n
    exact div_pos (by positivity) (size_pos n)
  · intro f x
    suffices ∀ y, rounded n y ∈ range g by
      unfold approx
      split
      · rw [← rounded_one n]
        exact this _
      · exact this _
    intro y
    obtain ⟨i,hi⟩ := rounded_finite n y
    exact ⟨i,hi.symm⟩

def residual (T : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (B (mesh T (n+1)) 0).indicator (fun _ => (1:ℝ)) x + 1 / size n + max (f x - size n) 0

variable {T : ℝ} {f : ℝ → ℝ}

theorem error_bound (hT : 0 < T) (n : ℕ) {x : ℝ} (hf : 0 ≤ f x) :
    ‖approx T f n x-f x‖ ≤ ‖lag T f (n+1) x-f x‖ + residual T f n x := by
  by_cases hx : x ∈ B (mesh T (n+1)) 0
  · have hzero : lag T f (n+1) x = 0 := by
      rw [lag,step_eq (mesh_pos hT (n+1)).le (by positivity : 0 < (2:ℕ)^(n+1)) hx]
      simp [meanBefore]
    rw [initial T f n hx,hzero,zero_sub,norm_neg,residual,indicator_of_mem hx]
    apply le_trans (norm_sub_le _ _)
    rw [norm_one]
    linarith [le_max_right (f x - size n) 0,div_nonneg (a := (1:ℝ)) zero_le_one (size_pos n).le]
  · rw [approx,ite_eq_right hx,residual,indicator_of_notMem hx,zero_add,Real.norm_eq_abs,
      Real.norm_eq_abs,← add_assoc]
    exact rounded_error n hf _

theorem residual_int (hf : IntegrableOn f (Ioc 0 T)) (n : ℕ) :
    IntegrableOn (residual T f n) (Ioc 0 T) :=
  (((integrable_const (1:ℝ)).indicator (measurable_B _ _)).add
    (integrable_const (1 / size n))).add
      ((hf.sub (integrable_const (size n))).sup (integrable_const (0:ℝ)))

theorem residual_limit (hf : IntegrableOn f (Ioc 0 T)) :
    Tendsto (fun n => ∫ x in Ioc 0 T, residual T f n x) atTop (𝓝 0) := by
  have hs : Tendsto size atTop atTop :=
    tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n => 1 / size n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
  conv_rhs => rw [← show (∫ _x in Ioc 0 T, (0:ℝ)) = 0 by simp]
  apply tendsto_integral_of_dominated_convergence (fun x => 2+|f x|)
  · intro n
    exact (residual_int hf n).aestronglyMeasurable
  · exact (integrable_const (2:ℝ)).add hf.abs
  · intro n
    apply Eventually.of_forall
    intro x
    have hh := size_ge n
    have hu : 1/size n ≤ 1 := (div_le_iff₀ (size_pos n)).mpr (by simpa)
    have hv : 0 ≤ 1/size n := div_nonneg zero_le_one (size_pos n).le
    have hm : max (f x - size n) 0 ≤ |f x| :=
      max_le (by linarith [le_abs_self (f x)]) (abs_nonneg _)
    have hg := le_max_right (f x-size n) 0
    rw [residual,Real.norm_eq_abs]
    by_cases he : x ∈ B (mesh T (n+1)) 0
    · rw [indicator_of_mem he,abs_of_nonneg (by linarith)]
      linarith
    · rw [indicator_of_notMem he,abs_of_nonneg (by linarith)]
      linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    refine hc.congr' ?_
    filter_upwards [hs.eventually (eventually_ge_atTop (f x)),
      ((mesh_limit T).comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds hx.1)] with n hn hn'
    have he : x ∉ B (mesh T (n+1)) 0 := by
      intro hh
      exact hn'.not_ge (by simpa using hh.2)
    rw [residual,indicator_of_notMem he,max_eq_right (sub_nonpos.mpr hn),zero_add,add_zero]

theorem approx_int (hT : 0 < T) (f : ℝ → ℝ) (n : ℕ) :
    IntegrableOn (approx T f n) (Ioc 0 T) := by
  have h := (step_int (mesh_pos hT (n+1)).le (2^(n+1)) f (rounded n)).1
  rw [domain] at h
  exact Integrable.piecewise (s := B (mesh T (n+1)) 0) (f := fun _ => (1:ℝ))
    (g := fun x => rounded n (lag T f (n+1) x)) (measurable_B _ _).nullMeasurableSet
    (integrable_const (1:ℝ)).integrableOn h.integrableOn

/-- Formula §6. -/
theorem approx_L1 (hT : 0 < T) (hf : IntegrableOn f (Ioc 0 T))
    (hp : ∀ᵐ x ∂dt T, 0 ≤ f x) :
    Tendsto (fun n => ∫ x in Ioc 0 T, ‖approx T f n x-f x‖) atTop (𝓝 0) := by
  have hu := ((lag_L1 hT hf).comp (tendsto_add_atTop_nat 1)).add (residual_limit hf)
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => integral_nonneg (fun _ => norm_nonneg _)) (fun n => ?_)
  have h₁ := ((lag_integrable hT f (n+1)).sub hf).norm
  have h₂ := residual_int hf n
  erw [← integral_add h₁ h₂]
  exact integral_mono_ae ((approx_int hT f n).sub hf).norm (h₁.add h₂)
    (hp.mono fun _ hx => error_bound hT n hx)

end LSV.Lag
