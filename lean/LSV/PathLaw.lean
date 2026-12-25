/-
Section 1: move from the original factor space to its joint continuous
path law without assuming that the original space is standard Borel.
All path equalities use a single null set. The last two lemmas identify
the c²μ row condition and the extra hypotheses of Corollary 1.2.
-/
module

public import LSV.Calibration

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
namespace LSV.Statement
variable {d r : ℕ} {D : Data d r} {S : Basis} {T : ℝ}
  {Y : Proc S (Vec d)} {B : Proc S (Vec r)}
  {Z Z' : S.Ω → InputPath d r T}

/-- A common measurable version in the *continuous* path space. -/
theorem joint_path_version {y : Vec d} {b : Vec r}
    (hY : Paths S T Y y) (hB : Paths S T B b) :
    ∃ Z, Represents S T Y B Z := by
  have h : ∀ᵐ w ∂S.P, Continuous (fun t : Icc 0 T => (Y t.val w,B t.val w)) := by
    filter_upwards [hY.paths,hB.paths] with w hy hb
    exact hy.domRestrict.prodMk hb.domRestrict
  obtain ⟨E,hE,mE,nE⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let g := fun w (t : Icc 0 T) => if w ∈ E then (0,0) else (Y t.val w,B t.val w)
  have hc (w : S.Ω) : Continuous (g w) := by
    by_cases hw : w ∈ E
    · simp only [g,ite_eq_left hw]
      exact continuous_const
    · simp only [g,ite_eq_right hw]
      exact not_not.mp (mt (@hE w) hw)
  refine ⟨fun w => ⟨g w,hc w⟩,ContinuousMap.measurable_iff_eval.mpr ?_,?_⟩
  · intro t
    have hy : Measurable (Y t.val) := hY.joint.comp (measurable_const.prodMk measurable_id)
    have hb : Measurable (B t.val) := hB.joint.comp (measurable_const.prodMk measurable_id)
    exact Measurable.ite mE measurable_const (hy.prodMk hb)
  · have hc' : ∀ᵐ w ∂S.P, w ∉ E := by simpa [ae_iff] using nE
    filter_upwards [hc'] with w hw
    exact fun t => ite_eq_right hw

theorem Represents.unique (h : Represents S T Y B Z) (h' : Represents S T Y B Z') :
    S.P.map Z = S.P.map Z' := by
  apply Measure.map_congr
  filter_upwards [h.2,h'.2] with w hw hw'
  exact ContinuousMap.ext fun t => (hw t).trans (hw' t).symm

theorem Represents.fst_law (h : Represents S T Y B Z) (t : Icc 0 T) :
    (S.P.map Z).map (fun z => (z t).1) = S.P.map (Y t.val) := by
  have hm : Measurable (fun z : InputPath d r T => (z t).1) :=
    (continuous_id.eval continuous_const).fst.measurable
  rw [Measure.map_map hm h.1]
  exact Measure.map_congr (h.2.mono fun w hw => congrArg Prod.fst (hw t))

theorem Factor.represents (N : Factor D) : ∃ Z, Represents N.S D.T N.Y N.B Z :=
  joint_path_version N.equation.paths N.noise.1

theorem SameInputLaw.marginal {N : Factor D}
    (h : SameInputLaw N S Y B) (t : ℝ) (ht : t ∈ Icc 0 D.T) :
    S.P.map (Y t) = N.η t := by
  obtain ⟨Z,Z₀,hz,hz₀,he⟩ := h
  exact (hz.fst_law ⟨t,ht⟩).symm.trans
    ((congrArg (fun μ : Measure (InputPath d r D.T) => μ.map
      (fun z => (z ⟨t,ht⟩).1)) he).trans (hz₀.fst_law ⟨t,ht⟩))

theorem valid_iff (M : Market D) (R : Rows d) [IsMarkovKernel R] :
    ValidRows M R ↔ ActiveRows M R := by
  have hc : Measurable (fun z => ENNReal.ofReal (D.c z ^ 2)) := (D.cm.pow_const _).ennreal_ofReal
  have hm := measurable_mean D R
  have ht : Measurable (fun p : ℝ × M.S.Ω => (p.1,M.X p.1 p.2)) :=
    measurable_fst.prodMk M.equation.paths.joint
  unfold ValidRows Market.weighted Market.occupationMeasure occupation ActiveRows
  have hb : MeasurableSet {z : ℝ × ℝ | ENNReal.ofReal (D.c z ^ 2) ≠ 0 →
      0 < m D R z.1 z.2 ∧ m D R z.1 z.2 < ∞} :=
    MeasurableSet.imp (measurableSet_eq_fun hc (measurable_const (a := (0:ℝ≥0∞)))).compl
      ((measurableSet_lt (measurable_const (a := (0:ℝ≥0∞))) hm).inter
        (measurableSet_lt hm (measurable_const (a := (∞:ℝ≥0∞)))))
  rw [ae_withDensity_iff hc,ae_map_iff ht.aemeasurable hb]
  simp only [ENNReal.ofReal_ne_zero_iff,sq_pos_iff]

/-- This is the implication from Theorem 1.1, not a proof of its premise. -/
theorem corollary_1_2_of_main (hm : Theorem1_1) (M : Market D) (N : Factor D)
    (hp : ∀ t ∈ Icc 0 D.T, ∀ y, 0 < D.G (t,y))
    (hc : ContinuousOn D.G ((Icc 0 D.T) ×ˢ (univ : Set (Vec d)))) :
    Nonempty (Coupling M N) :=
  let ⟨h1,h2⟩ := corollary_1_2_inputs M N hp hc
  hm d r D M N h1 h2

end LSV.Statement
