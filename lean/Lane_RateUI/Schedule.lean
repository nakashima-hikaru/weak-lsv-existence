module

public import Lane_RateUI.Encoding
public import Lane_RateUI.TimeMesh

@[expose] public section

/-! All schedule axioms of §6 from the input laws, including |ρ|=1.
The shock for cell k is the standardized increment of the projected
driver; past observations are stopped paths in the same Polish space. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval
namespace LSV.RateControl
open LSV.Statement LSV.Identification
namespace Input

variable {d r : ℕ} {D : Data d r}

open LSV.TerminalLaw LSV.Glue LSV.RateControl.Dyadic

lemma time_order (n : ℕ) : Monotone (boundary n) := by
  intro i j hij
  unfold boundary
  apply monotone_projIcc
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (Lag.mesh_pos zero_lt_one _).le

lemma step_length {n k : ℕ} (hk : k < 2^(n+1)) :
    (boundary n (k+1) : ℝ) - boundary n k = mesh₁ n := by
  rw [boundary_val hk,boundary_val hk.le,Nat.cast_succ]
  ring

def dep (ρ : Vec r) (t : I) (z : Trail d r) : ℝ := linear ρ (blend ρ) (z t)

lemma dep_meas (ρ : Vec r) (t : I) : Measurable (dep (d:=d) ρ t) :=
  (linear_cont ρ (blend ρ)).measurable.comp (ContinuousMap.measurable_eval t)

def shock (ρ : Vec r) (n k : ℕ) (z : Trail d r) : ℝ :=
  (dep ρ (boundary n (k+1)) z - dep ρ (boundary n k) z) / Real.sqrt (mesh₁ n)

lemma shock_meas (ρ : Vec r) (n k : ℕ) : Measurable (shock (d:=d) ρ n k) :=
  ((dep_meas ρ _).sub (dep_meas ρ _)).div_const _

lemma shock_saved (ρ : Vec r) (n : ℕ) {j k : ℕ} (h : k < j) (z : Trail d r) :
    shock ρ n k z = shock ρ n k ((hist d r).cut (boundary n j) z) := by
  have ha := time_order n (show k+1 ≤ j from h)
  have hb := time_order n h.le
  simp only [shock,dep,hist,Past.canonical,ContinuousMap.coe_mk,min_eq_left ha,min_eq_left hb]

lemma normal_scale {δ : ℝ} (h : 0 < δ) :
    (gaussianReal 0 δ.toNNReal).map (· / Real.sqrt δ) = (normal : Measure ℝ) := by
  rw [gaussianReal_map_div_const,zero_div]
  change gaussianReal 0 _ = gaussianReal 0 1
  have he : NNReal.mk ((Real.sqrt δ)^2) (sq_nonneg _) = δ.toNNReal :=
    NNReal.eq (by rw [Real.coe_toNNReal _ h.le]; exact Real.sq_sqrt h.le)
  rw [he,div_self (Real.toNNReal_pos.mpr h).ne']


variable {N : Factor D} {M : Market D}

namespace Encoding
variable (C : Encoding N M)

lemma shock_fresh (hT : D.T = 1) {n k : ℕ} (hk : k < 2^(n+1)) :
    Fresh (C.Q : Measure (Trail d r)) ((hist d r).raw (boundary n k))
      (shock D.ρ n k) (normal : Measure ℝ) := by
  have ht := C.raw_fresh hT D.ρ (blend D.ρ) (time_order n (Nat.le_succ k))
  rw [blend_variance D.ρ D.corr,mul_one,step_length hk] at ht
  have hp : 0 < mesh₁ n := Lag.mesh_pos zero_lt_one _
  intro E hE A hA
  have hm : Measurable (· / Real.sqrt (mesh₁ n)) := measurable_id.div_const _
  rw [← normal_scale hp, Measure.map_apply hm hA]
  exact ht E hE ((· / Real.sqrt (mesh₁ n)) ⁻¹' A) (hm hA)

theorem shock_law (hT : D.T = 1) {n k : ℕ} (hk : k < 2^(n+1)) :
    MeasurePreserving (shock D.ρ n k) (C.Q : Measure (Trail d r)) (normal : Measure ℝ) :=
  ⟨shock_meas _ _ _,((C.shock_fresh hT hk).hasLaw (shock_meas _ _ _)).map_eq⟩

theorem shock_independent (hT : D.T = 1) {n k : ℕ} (hk : k < 2^(n+1)) :
    IndepFun ((hist d r).cut (boundary n k)) (shock D.ρ n k)
      (C.Q : Measure (Trail d r)) :=
  (C.shock_fresh hT hk).indep.symm

def schedule (hT : D.T = 1) (n : ℕ) : Schedule (Trail d r) (Trail d r) where
  base := C.Q
  steps := 2^(n+1)
  history k := (hist d r).cut (boundary n k)
  shock := Input.shock D.ρ n
  history_meas _ := (hist d r).cut_meas _
  shock_meas _ := Input.shock_meas _ _ _
  normal_law _ hk := C.shock_law hT hk
  independent _ hk := C.shock_independent hT hk
  past k _ h :=
    ⟨(hist d r).cut (boundary n k),(hist d r).cut_meas _,
      fun z => ((hist d r).nest (time_order n h) z).symm⟩
  known _ _ h := ⟨Input.shock D.ρ n _,Input.shock_meas _ _ _,shock_saved D.ρ n h⟩

end Encoding
end Input
end LSV.RateControl
