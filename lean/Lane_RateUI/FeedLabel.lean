module

public import Lane_RateUI.FactorFeed
public import Lane_RateUI.Schedule

@[expose] public section

/-! §6. Extract the finite label of the next cell from precisely the
stopped history made available by the Gaussian schedule. No completion
or almost-sure choice occurs in this map: it is Borel on all histories. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval
namespace LSV.RateControl
open LSV.Statement LSV.Identification
namespace Input

variable {d r : ℕ} {D : Data d r}

open LSV.GridStop Past LSV.RateControl.Dyadic

variable {N : Factor D} {M : Market D}



namespace Feed

variable {C : Encoding N M} (V : Feed C)

lemma label_mem (n k : ℕ) (z : Trail d r) :
    Dyadic.label n (V.v z) k ∈ Set.range (labels n) := by
  obtain ⟨a,ha⟩ := label_values n k (V.v z)
  obtain ⟨i,hi⟩ := LSV.Lag.rounded_finite n a
  exact ⟨i,(ha.trans hi).symm⟩

def label (n k : ℕ) (z : Trail d r) : Fin ((n+1)^2) :=
  decode (labels n) ⟨0,by positivity⟩ (Dyadic.label n (V.v z) k)

lemma label_meas (n k : ℕ) : Measurable (V.label n k) :=
  (decode_meas _ _).comp (Dyadic.label_meas V.known n k)

lemma label_read (n k : ℕ) (z : Trail d r) :
    labels n (V.label n k z) = Dyadic.label n (V.v z) k :=
  decode_mem _ (V.label_mem n k z)

theorem next_label_eq {n k : ℕ} (hk : k ≤ 2^(n+1)) (z : Trail d r) :
    Dyadic.label n (V.v ((hist d r).cut (boundary n k) z)) k =
      Dyadic.label n (V.v z) k := by
  cases k with
  | zero => rfl
  | succ k =>
    let b := boundary n (k+1)
    have hx : V.v ((hist d r).cut b z) =ᵐ[volume.restrict (cell₁ n k)] V.v z := by
      filter_upwards [ae_restrict_mem (LSV.Lag.measurable_B _ _)] with s hs
      have h₀ : 0 ≤ s := le_trans (mul_nonneg (Nat.cast_nonneg k)
        (LSV.Lag.mesh_pos zero_lt_one _).le) hs.1.le
      have hsb : s ≤ (b:ℝ) := by
        rw [show (b:ℝ) = ((k+1:ℕ):ℝ)*mesh₁ n from boundary_val hk,Nat.cast_succ]
        exact hs.2
      exact weight_stopped M V.γ (s:=⟨s,h₀,hsb.trans b.property.2⟩) (t:=b) hsb z
    change prev n k (V.v ((hist d r).cut b z)) = prev n k (V.v z)
    rw [prev,prev,integrableOn_congr_fun_ae hx, integral_congr_ae hx]

lemma stopped_label {n k : ℕ} (hk : k ≤ 2^(n+1)) (z : Trail d r) :
    V.label n k ((hist d r).cut (boundary n k) z) = V.label n k z := by
  unfold label
  rw [V.next_label_eq hk]

theorem actual (hT : D.T = 1) {n k : ℕ} (hk : k < 2^(n+1)) (z : Trail d r) :
    labels n (V.label n k ((C.schedule hT n).history k z)) =
      Dyadic.label n (V.v z) k := by
  rw [V.label_read]
  exact V.next_label_eq hk.le z

theorem actual_pred (hT : D.T = 1) {n k : ℕ} (hk : k < 2^(n+1))
    {t : I} (ht : t ∈ Ioc (boundary n k) (boundary n (k+1))) (z : Trail d r) :
    labels n (V.label n k ((C.schedule hT n).history k z)) = feed V.v n t z := by
  rw [V.actual hT hk,feed,Dyadic.at_cell hk ((cell_iff hk t).mp ht)]

theorem labels_injective (n : ℕ) : Function.Injective (labels n) := by
  intro i j hij
  have hh : (i.val:ℝ)+1 = (j.val:ℝ)+1 := (div_left_inj₀ (LSV.Lag.size_pos n).ne').mp hij
  exact Fin.ext (by exact_mod_cast add_right_cancel hh)

end Feed
end Input
end LSV.RateControl
