module

public import Lane_Product.SpreadComparison

@[expose] public section

/-!
# Section 8. Exact averaging on the spread grid.

The operator here is fixed independently of the test label. It uses
the **full** cells at the end nodes as required by §5.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace LSV.ProductMeasure.Spread
open BernsteinGrid

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℝ × Ω → Node N} {g : ST → ℝ}

def avg (g : ST → ℝ) (t : ℝ) (i : Node N) :=
  (N:ℝ) * ∫ y in cell N i.val, g (t,y) ∂spreadVol

theorem avg_meas (hg : Measurable g) (i : Node N) :
    Measurable (fun t => avg g t i) :=
  measurable_const.mul (hg.stronglyMeasurable.integral_prod_right').measurable

theorem avg_bound (hN : 0 < N) (hg : UnitTest g) (t : ℝ) (i : Node N) :
    ‖avg g t i‖ ≤ 1 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have he := norm_setIntegral_le_of_norm_le_const
    (f := fun y => g (t,y)) (measure_lt_top spreadVol (cell N i.val))
    (fun y _ => hg.bound (t,y))
  rw [one_mul,cell_length hN (Nat.le_of_lt_succ i.isLt)] at he
  rw [avg,norm_mul,Real.norm_of_nonneg hn.le]
  exact (mul_le_mul_of_nonneg_left he hn.le).trans_eq (mul_inv_cancel₀ hn.ne')

theorem avg_variable (hg : Measurable g) (hk : Measurable K) :
    Measurable (fun x : ℝ × Ω => avg g x.1 (K x)) := by
  have ht : (fun x : ℝ × Ω => avg g x.1 (K x)) = fun x =>
      ∑ i : Node N, if K x = i then avg g x.1 i else 0 := by
    funext x
    simp
  rw [ht]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_eq_fun hk measurable_const)
      ((avg_meas hg i).comp measurable_fst) measurable_const

def cellAverage (hN : 0 < N) (hk : Measurable K) : Averager ST (ℝ × Ω) where
  apply z x := avg z x.1 (K x)
  preserve _ hz := ⟨avg_variable hz.measurable hk,fun x => avg_bound hN hz x.1 (K x)⟩

/-- A marked one-time observation, indexed by price node. -/
def massAt (P : Measure Ω) (k : Ω → Node N) (f : Ω → ℝ) (i : Node N) :=
  ∫ w, if k w = i then f w else 0 ∂P

theorem avg_mark {k : Ω → Node N} {f : Ω → ℝ} (hk : Measurable k)
    (hi : Integrable f P) (t : ℝ) :
    (∫ w, avg g t (k w) * f w ∂P) =
      ∑ i : Node N, avg g t i * massAt P k f i := by
  have h₁ : (fun w => avg g t (k w) * f w) = fun w =>
      ∑ i : Node N, avg g t i * (if k w = i then f w else 0) := by
    funext w
    simp [mul_ite]
  rw [h₁,integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  · intro i _
    let : DecidablePred (· ∈ {w | k w = i}) := fun w => inferInstanceAs (Decidable (k w = i))
    exact (Integrable.piecewise (measurableSet_eq_fun hk (measurable_const (a := i))).nullMeasurableSet
      hi.integrableOn (integrable_zero _ _ _).integrableOn).const_mul (avg g t i)

theorem avg_steps (hg : UnitTest g) (t : ℝ) (v : ℕ → ℝ) :
    (∫ y, g (t,y) * steps N v y ∂spreadVol) =
      ∑ i : Node N, (∫ y in cell N i.val, g (t,y) ∂spreadVol) * v i.val := by
  have he : (fun y => g (t,y) * steps N v y) = fun y =>
      ∑ i : Node N, (cell N i.val).indicator (fun u => g (t,u)*v i.val) y := by
    funext y
    rw [steps, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases h : y ∈ cell N i.val <;> simp [h]
  rw [he,integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator (cell_meas N _),integral_mul_const]
  · intro i _
    have hgi : Integrable (fun y => g (t,y)) spreadVol :=
      (integrable_const (1:ℝ)).mono'
        (hg.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun y => hg.bound _)
    exact (hgi.mul_const _).indicator (cell_meas N _)

/-- A cell condition requires only weighted node masses; no conditional
probability on a zero-mass cell has to be chosen. -/
def CellCharge (P : Measure Ω) (k : Ω → Node N) (f : Ω → ℝ)
    (v : ℕ → ℝ) (r : ℝ → ℝ) :=
  ∀ i : Node N, ∀ y ∈ cell N i.val, v i.val * r y = (N:ℝ) * massAt P k f i

theorem CellCharge.identity {k : Ω → Node N} {f : Ω → ℝ} {v : ℕ → ℝ}
    {r : ℝ → ℝ} (h : CellCharge P k f v r)
    (hk : Measurable k) (hi : Integrable f P) (hg : UnitTest g) (t : ℝ) :
    (∫ y, g (t,y) * (steps N v y * r y) ∂spreadVol) =
      ∫ w, avg g t (k w) * f w ∂P := by
  let u : ℕ → ℝ := fun i => if he : i < N+1 then (N:ℝ) * massAt P k f ⟨i,he⟩ else 0
  have hu (y : ℝ) : steps N v y * r y = steps N u y := by
    by_cases h' : ∃ i ≤ N, y ∈ cell N i
    · obtain ⟨i,hi,hy⟩ := h'
      rw [steps_eq _ hi hy,steps_eq _ hi hy]
      have he : i < N+1 := Nat.lt_succ_of_le hi
      simpa only [u,dite_eq_left he] using h ⟨i,he⟩ y hy
    · push Not at h'
      rw [steps_zero _ h',steps_zero _ h',zero_mul]
  simp_rw [hu]
  rw [avg_steps hg,avg_mark hk hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show u i.val = _ from dite_eq_left i.isLt, avg]
  ring

end LSV.ProductMeasure.Spread
