module

public import Lane_RateUI.InputBasis
public import LSV.PathLaw

@[expose] public section

/-! §6. Continuous canonical coordinates for (Y,B,B⊥) on the unit clock.
A common measurable modification suffices.  Its stopped versions need only
be measurable modulo null events in the original product at each time;
we do not presume completeness of any input filtration. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval
namespace LSV.RateControl
open LSV.Statement LSV.Identification
namespace Input

variable {d r : ℕ} {D : Data d r}

open scoped Classical

structure Encoding (N : Factor D) (M : Market D) where
  code : space N M → Trail d r
  measurable : Measurable code
  agrees : ∀ᵐ p ∂law N M, ∀ t : I, code p t = point N M t p

/-- Only a unit-horizon identity is used; deterministic scaling is separate. -/
theorem exists_encoding (N : Factor D) (M : Market D) (hT : D.T = 1) :
    Nonempty (Encoding N M) := by
  have h : ∀ᵐ p ∂law N M, Continuous (fun t : I => point N M t p) := by
    filter_upwards [point_ae N M] with p hp
    rw [hT] at hp
    exact hp.domRestrict
  obtain ⟨A,hA,ha,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let f := fun p (t : I) => if p ∈ A then (0 : State d r) else point N M t p
  have hf (p) : Continuous (f p) := by
    by_cases hp : p ∈ A
    · simp only [f,ite_eq_left hp]
      exact continuous_const
    · simp only [f,ite_eq_right hp]
      exact not_not.mp (mt (@hA p) hp)
  refine ⟨⟨fun p => ⟨f p,hf p⟩,ContinuousMap.measurable_iff_eval.mpr ?_,?_⟩⟩
  · intro t
    exact Measurable.ite ha measurable_const ((point_joint N M).comp
      (measurable_const.prodMk measurable_id))
  · have hb : ∀ᵐ p ∂law N M, p ∉ A := by simpa [ae_iff] using hn
    filter_upwards [hb] with p hp
    exact fun t => ite_eq_right hp

def source (N : Factor D) (M : Market D) (hT : D.T = 1) : Encoding N M :=
  Classical.choice (exists_encoding N M hT)


variable {N : Factor D} {M : Market D}

namespace Encoding
variable (C : Encoding N M)

def Q : ProbabilityMeasure (Trail d r) := ⟨(law N M).map C.code,inferInstance⟩

theorem preserves : MeasurePreserving C.code (law N M) (C.Q : Measure (Trail d r)) :=
  ⟨C.measurable,rfl⟩

lemma agree_at (s : I) :
    (fun p => C.code p s) =ᵐ[law N M] point N M s :=
  C.agrees.mono (fun _ h => h s)

lemma stopped_measurable (hT : D.T = 1) (s : I) :
    Measurable[eventuallyMeasurableSpace (field N M s) (ae (law N M))]
      ((hist d r).cut s ∘ C.code) := by
  let : MeasurableSpace (space N M) := eventuallyMeasurableSpace (field N M s) (ae (law N M))
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t A hA
  let u := min t s
  have h : Measurable[field N M s] (point N M u) :=
    point_adapted N M u.property.1 (show (u:ℝ) ≤ s from min_le_right t s)
      (hT.symm ▸ s.property.2)
  refine ⟨point N M u ⁻¹' A,h hA,?_⟩
  filter_upwards [C.agree_at u] with p hp
  change C.code p u ∈ A ↔ point N M u p ∈ A
  rw [hp]

lemma raw_event (hT : D.T = 1) {s : I} {A : Set (Trail d r)}
    (hA : MeasurableSet[(hist d r).raw s] A) :
    ∃ E : Set (space N M), MeasurableSet[field N M s] E ∧
      C.code ⁻¹' A =ᵐ[law N M] E := by
  obtain ⟨D,hD,rfl⟩ := hA
  exact C.stopped_measurable hT s hD

lemma raw_fresh (hT : D.T = 1) (u : Vec r) (c : ℝ) {s t : I} (hst : s ≤ t) :
    Fresh (C.Q : Measure (Trail d r)) ((hist d r).raw s)
      (fun z => linear u c (z t) - linear u c (z s))
      (gaussianReal 0 ((((t:ℝ)-s)*(dot u u + c^2)).toNNReal)) := by
  intro A hA B hB
  obtain ⟨E,hE,he⟩ := C.raw_event hT hA
  have hX (s : I) : Measurable (fun z : Trail d r => linear u c (z s)) :=
    (linear_cont u c).measurable.comp (ContinuousMap.measurable_eval s)
  have ha := (hist d r).raw.le s _ hA
  have hD : Measurable (fun z : Trail d r => linear u c (z t) - linear u c (z s)) :=
    (hX t).sub (hX s)
  rw [← C.preserves.map_eq,Measure.map_apply C.measurable
      (ha.inter (hD hB)),Measure.map_apply C.measurable ha,measure_congr he]
  refine Eq.trans (measure_congr ?_) (point_fresh N M u c s.property.1
    (show (s:ℝ) ≤ t from hst) (hT.symm ▸ t.property.2) E hE B hB)
  filter_upwards [he,C.agrees] with p h pth
  simp only [mem_preimage,mem_inter_iff] at h ⊢
  simp only [h,pth]

theorem starts :
    ∀ᵐ z ∂(C.Q : Measure (Trail d r)), z 0 = (D.y₀,0,0) := by
  change ∀ᵐ z ∂(law N M).map C.code, z (0 : I) = (D.y₀,0,0)
  rw [ae_map_iff C.measurable.aemeasurable (measurableSet_eq_fun
    (ContinuousMap.measurable_eval _) measurable_const)]
  filter_upwards [C.agrees,Measure.quasiMeasurePreserving_fst.ae N.equation.paths.starts,
    Measure.quasiMeasurePreserving_fst.ae N.noise.1.starts,
    Measure.quasiMeasurePreserving_snd.ae M.noise.1.starts] with p hc hy hb hw
  rw [hc]
  exact Prod.ext hy (Prod.ext hb hw)

end Encoding
end Input
end LSV.RateControl
