module

public import Lane_Flux.ScalePaths

@[expose] public section

/-!
# Theorem 1.1. Rescaling both weak input equations

The proofs work on either side of the time change. The time-changed
driving path has reciprocal square-root scale, the diffusion has
square-root scale, and the drift has linear scale.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal
namespace LSV.BernsteinGrid

variable {a T U : ℝ} {S : Basis} {d r : ℕ}

lemma scaleScalar {X W H : Proc S ℝ} {x : ℝ}
    (ha : 0 < a) (he : a*U = T) (h : ScalarEquation S T x X W H) :
    ScalarEquation (scaleBasis S ha) U x (scaleProc ha X) (scaleBrown ha W)
      (fun t ω ↦ √a * H (a*t) ω) := by
  refine ⟨scalePaths ha he h.paths,?_,?_⟩
  · exact h.finite.mono fun ω hω ↦
      scaleTime_square_int ha he (f := fun s ↦ H s ω) hω
  intro t ht
  refine (h.equation (a*t) (scaleTime_mem ha he ht)).congr
    (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
  · exact (scaleTime_ito ha (fun s ↦ H s ω) (fun s ↦ W s ω) t n).symm
  · exact congrArg (fun v ↦ X (a*t) ω - x + v / 2)
      (scaleTime_integral_sq ha t (fun s ↦ H s ω)).symm

lemma scaleFactorEq {D D' : Data d r} {Y : Proc S (Vec d)} {B : Proc S (Vec r)}
    (ha : 0 < a) (he : a*D'.T = D.T) (hy : D'.y₀ = D.y₀)
    (hb : ∀ t y i, D'.b (t,y) i = a * D.b (a*t,y) i)
    (hβ : ∀ t y i j, D'.beta (t,y) i j = √a * D.beta (a*t,y) i j)
    (h : FactorEquation D S Y B) :
    FactorEquation D' (scaleBasis S ha) (scaleProc ha Y) (scaleBrownVec ha B) := by
  refine ⟨hy.symm ▸ scalePaths ha he h.paths,?_,?_,?_⟩
  · filter_upwards [h.drift] with ω hω i
    simp_rw [hb]
    exact (scaleTime_int ha he (hω i)).const_mul _
  · filter_upwards [h.diffusion] with ω hω i j
    simp_rw [hβ]
    exact scaleTime_square_int ha he (f := fun s ↦ D.beta (s,Y s ω) i j) (hω i j)
  intro t ht i
  refine (h.equation (a*t) (scaleTime_mem ha he ht) i).congr
    (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
  · simp_rw [hβ]
    exact Finset.sum_congr rfl fun j _ ↦
      (scaleTime_ito ha (fun s ↦ D.beta (s,Y s ω) i j) (fun s ↦ B s ω j) t n).symm
  · simp_rw [hb,hy]
    exact congrArg (fun v ↦ Y (a*t) ω i - D.y₀ i - v)
      (scaleTime_drift ha t (fun s ↦ D.b (s,Y s ω) i)).symm

lemma scaleForward {X : Proc S ℝ} (ha : 0 < a) (he : a*U = T) :
    ForwardMartingale (scaleBasis S ha) U (scaleProc ha X) ↔ ForwardMartingale S T X := by
  constructor
  · rintro ⟨hI,hM⟩
    have hI' (t : ℝ) (ht : t ∈ Icc 0 T) : t/a ∈ Icc 0 U :=
      ⟨div_nonneg ht.1 ha.le,(div_le_iff₀' ha).mpr (ht.2.trans he.ge)⟩
    constructor
    · intro t ht
      have hit := hI _ (hI' t ht)
      change Integrable (fun ω ↦ Real.exp (X (a*(t/a)) ω)) S.P at hit
      rwa [mul_div_cancel₀ _ ha.ne'] at hit
    intro s t hs hst ht E hE
    have hm : MeasurableSet[(scaleBasis S ha).F (s/a)] E := by
      change MeasurableSet[S.F (a*(s/a))] E
      rwa [mul_div_cancel₀ _ ha.ne']
    have hi := hM (s/a) (t/a) (div_nonneg hs ha.le) (div_le_div_of_nonneg_right hst ha.le)
      (hI' _ ⟨hs.trans hst,ht⟩).2 E hm
    change (∫ ω in E, Real.exp (X (a*(s/a)) ω) ∂S.P) =
      ∫ ω in E, Real.exp (X (a*(t/a)) ω) ∂S.P at hi
    rwa [mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ ha.ne'] at hi
  · rintro ⟨hI,hM⟩
    exact ⟨fun _ ht ↦ hI _ (scaleTime_mem ha he ht),
      fun s t hs hst ht E hE ↦ hM (a*s) (a*t) (mul_nonneg ha.le hs)
        (mul_le_mul_of_nonneg_left hst ha.le)
        ((mul_le_mul_of_nonneg_left ht ha.le).trans he.le) E hE⟩

end LSV.BernsteinGrid
