module

public import Lane_Product.CoarseLag
public import Lane_RateUI.Segments

@[expose] public section

/-!
# §8. The frozen coarse value is known before the fine segment.
The argument uses nesting of the actual stopped base history and
the integer alignment of the two dyadic grids.
-/
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal unitInterval
namespace LSV.ProductMeasure.Spread
open BernsteinGrid BernsteinGrid.Block Glue RateControl
open RateControl.Dyadic

theorem lag_boundary_le {m n i l : ℕ} (hm : m ≤ n)
    (hi : i ≤ 2^(m+1)) (hl : l < 2^(n+1))
    (h : boundary m i < boundary n (l+1)) :
    boundary m i ≤ boundary n l := by
  have hmsh : mesh₁ m = ((2^(n-m):ℕ):ℝ) * mesh₁ n := by
    unfold mesh₁ Lag.mesh
    have he : (2:ℝ)^(n+1) = (2:ℝ)^(n-m) * (2:ℝ)^(m+1) := by
      rw [← pow_add,show n-m+(m+1) = n+1 by omega]
    push_cast
    rw [he]
    field_simp
  have hd : 0 < mesh₁ n := Lag.mesh_pos zero_lt_one _
  have hh : (boundary m i : ℝ) < boundary n (l+1) := h
  rw [boundary_val hi,boundary_val hl,hmsh,← mul_assoc] at hh
  have h₀ : i * 2^(n-m) < l + 1 := by exact_mod_cast (lt_of_mul_lt_mul_right hh hd.le)
  change (boundary m i : ℝ) ≤ boundary n l
  rw [boundary_val hi,boundary_val hl.le,hmsh,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Nat.le_of_lt_succ h₀)) hd.le

open Statement Identification RateControl.Input
variable {d r : ℕ} {D : Data d r} {N : Factor D} {M : Market D}
  {C : RateControl.Input.Encoding N M} (V : RateControl.Input.Feed C)
  {H S ι : Type*} [MeasurableSpace H] [MeasurableSpace S] [MeasurableSpace ι]
  (p : Policy (Trail d r) (Trail d r) H S ι) {hT : D.T = 1} {n : ℕ}

theorem lag_known (he : p.schedule = C.schedule hT n)
    {m : ℕ} (hm : m ≤ n+1) (i : Fin (2^m)) {l : ℕ} (hl : l < 2^(n+1))
    (ht : (i.val:ℝ) * Lag.mesh 1 m < (boundary n (l+1) : ℝ)) :
    Measurable[p.past l] (lagValue V.v m i ∘ Prod.fst) := by
  cases m with
  | zero => exact measurable_const
  | succ m =>
    have hb : boundary m i.val ≤ boundary n l := by
      apply lag_boundary_le (Nat.le_of_succ_le_succ hm) i.isLt.le hl
      change (boundary m i.val : ℝ) < boundary n (l+1)
      rw [boundary_val i.isLt.le]
      exact ht
    have h₁ : Measurable[p.past l] (p.schedule.history l ∘
        (Prod.fst : Space (Trail d r) H S → _)) :=
      measurable_fst.comp (comap_measurable (p.observed l))
    rw [he] at h₁
    have h₂ := (Dyadic.label_meas V.known m i.val).comp h₁
    convert h₂ using 1
    funext w
    let z := w.1
    let b := boundary m i.val
    let c := boundary n l
    change Dyadic.label m (V.v z) i.val =
      Dyadic.label m (V.v ((hist d r).cut c z)) i.val
    rw [← V.next_label_eq i.isLt.le z,← V.next_label_eq i.isLt.le ((hist d r).cut c z),
      (hist d r).nest hb]

end LSV.ProductMeasure.Spread
