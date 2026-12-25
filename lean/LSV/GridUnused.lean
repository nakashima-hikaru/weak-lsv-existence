module

public import LSV.GridNormalizedCost
public import LSV.FillClock

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped NNReal unitInterval
namespace LSV.BernsteinGrid.Block
open Arrows
variable {ι : Type*} [Fintype ι] {N : ℕ} (B : Block ι N)

/-- Affine parameter on one block; even a zero-length block is allowed here. -/
def time (t : I) := B.s + (B.b - B.s) * (t:ℝ)

theorem time_mem (t : I) : B.time t ∈ Icc B.s B.b := by
  unfold time
  constructor <;> nlinarith [B.le,t.2.1,t.2.2]

theorem time_strict (h : B.s < B.b) : StrictMono B.time := by
  intro x y hxy
  exact add_lt_add_right (mul_lt_mul_of_pos_left (show (x:ℝ)<y from hxy) (sub_pos.2 h)) _

theorem time_mono : Monotone B.time := by
  intro x y hxy
  exact add_le_add_right (mul_le_mul_of_nonneg_left (show (x:ℝ)≤y from hxy)
    (sub_nonneg.2 B.le)) _

theorem time_cont : Continuous B.time := by unfold time; fun_prop

@[simp] theorem time_start : B.time 0 = B.s := by simp [time]

@[simp] theorem time_end : B.time 1 = B.b := by simp [time]

def historyI : Filtration I (inferInstance : MeasurableSpace (Cloud N)) where
  seq := fun t ↦ history Prod.fst (B.time t)
  mono' := fun _ _ h ↦ (history Prod.fst).mono (B.time_mono h)
  le' := fun t ↦ (history Prod.fst).le (B.time t)

theorem restrict_mart {i : ι} {X : ℝ → Cloud N → ℝ}
    (h : Martingale X (history Prod.fst) (B.law i)) :
    Martingale (fun t ↦ X (B.time t)) B.historyI (B.law i) :=
  ⟨fun _t ↦ h.1 _,fun _ _ hst ↦ h.2 _ _ (B.time_mono hst)⟩

/-- Part of the segment during which the instantaneous variance is below κ. -/
def unused (i : ι) (k₀ : Node N) (κ : ℝ) (t : I) (ω : Cloud N) :=
  ∫ u in Ioc B.s (B.time t), gap κ (B.variance i k₀ ω u)

theorem section_measurable {E : Type} [MeasurableSpace E]
    {f : E → ℝ → ℝ} (hf : Measurable (fun z : E × ℝ ↦ f z.1 z.2)) (e : E) :
    Measurable (f e) := hf.comp ((measurable_const (a:=e)).prodMk measurable_id')

theorem gap_int (i : ι) (k₀ : Node N) (κ : ℝ) (t : I) (ω : Cloud N) :
    IntegrableOn (fun u ↦ gap κ (B.variance i k₀ ω u)) (Ioc B.s (B.time t)) := by
  have hgap : Measurable (gap κ) :=
    Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const
  have hV : Measurable (B.variance i k₀ ω) :=
    section_measurable (f:=B.variance i k₀) (B.variance_meas i k₀) ω
  exact (integrableOn_const (C:=(1:ℝ)) measure_Ioc_lt_top.ne).mono'
    (hgap.comp hV).aestronglyMeasurable
    (ae_of_all _ fun u ↦ by simp only [Real.norm_eq_abs,gap];split <;> norm_num)

theorem unused_nonneg (i : ι) (k₀ : Node N) (κ : ℝ) (t : I) (ω : Cloud N) :
    0 ≤ B.unused i k₀ κ t ω :=
  integral_nonneg (fun u ↦ by unfold gap;split <;> simp)

theorem unused_mono (i : ι) (k₀ : Node N) (κ : ℝ) (ω : Cloud N) :
    Monotone (fun t ↦ B.unused i k₀ κ t ω) :=
  fun _ _ h ↦ setIntegral_mono_set (B.gap_int i k₀ κ _ ω)
    (ae_of_all _ fun u ↦ by simp [gap]; split <;> simp)
    (Eventually.of_forall fun _ hu ↦ ⟨hu.1,hu.2.trans (B.time_mono h)⟩)

theorem length_integral (t : I) :
    (∫ _u in Ioc B.s (B.time t), (1:ℝ)) = B.time t - B.s := by
  simp [Real.volume_real_Ioc, (B.time_mem t).1]

theorem unused_le (i : ι) (k₀ : Node N) (κ : ℝ) (t : I) (ω : Cloud N) :
    B.unused i k₀ κ t ω ≤ B.time t - B.s := by
  rw [← B.length_integral t]
  exact setIntegral_mono_on (B.gap_int _ _ _ _ _) (integrableOn_const measure_Ioc_lt_top.ne)
    measurableSet_Ioc fun _ _ ↦ by unfold gap; split <;> simp

end LSV.BernsteinGrid.Block
