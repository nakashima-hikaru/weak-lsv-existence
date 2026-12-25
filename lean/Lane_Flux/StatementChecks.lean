module

public import Lane_Flux.ConditionalPush

@[expose] public section

/-!
# §1. The active-set domain and the calibration measure

The subtype formulation of (A2) uses only the relative Borel structure
and Lebesgue measure on E. Calibration is equality of positive measures,
without any finiteness assumption on the integrated price variance.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology LSV.Statement
open scoped ENNReal NNReal Classical
namespace LSV.BernsteinGrid

variable {d r : ℕ} {D : Data d r} {M : Market D} {N : Factor D}
  {γ : ℝ → ℝ} {S : Basis} {Y : Proc S (Vec d)} {U : Proc S ℝ}

/-- The literal form of the hypothesis on the space E, without any
extension of the deterministic weight to times outside E. -/
def nativeA2 (M : Market D) (N : Factor D) : Prop :=
  ∃ γ : M.active → Ioi (0 : ℝ), Measurable γ ∧
    ∀ᵐ ω ∂N.S.P,
      (∫⁻ t : M.active, ENNReal.ofReal ((γ t).val * D.G (t.val,N.Y t.val ω))
        ∂(volume.comap (Subtype.val : M.active → ℝ))) < ∞

theorem a2_iff_native (M : Market D) (N : Factor D) : A2 M N ↔ nativeA2 M N := by
  constructor
  · rintro ⟨γ,hγ,hp,hi⟩
    refine ⟨fun t ↦ ⟨γ t.val,hp _ t.property⟩,
      (hγ.comp measurable_subtype_coe).subtype_mk,?_⟩
    filter_upwards [hi] with ω hω
    rw [← lintegral_subtype_comap (measurable_active M)] at hω
    exact hω
  · rintro ⟨γ,hγ,hi⟩
    obtain ⟨g,hg,he⟩ := (MeasurableEmbedding.subtype_coe (measurable_active M)).exists_measurable_extend
      (measurable_subtype_coe.comp hγ) (fun _ ↦ ⟨0⟩)
    have he' (t : M.active) : g t.val = (γ t).val := congrFun he t
    refine ⟨g,hg,fun t ht ↦ ?_,?_⟩
    · exact (he' ⟨t,ht⟩).symm ▸ (γ ⟨t,ht⟩).property
    · filter_upwards [hi] with ω hω
      rw [← lintegral_subtype_comap (measurable_active M)]
      simp_rw [he']
      exact hω

theorem calibration_rows (C : Coupling M N) :
    ∀ᵐ z ∂M.occupationMeasure,
      (∫⁻ y, ENNReal.ofReal ((A D C.R z.1 z.2 y)^2) ∂C.R z) =
        ENNReal.ofReal (D.c z ^ 2) := by
  have h := C.valid
  rw [ValidRows, Market.weighted, ae_withDensity_iff (D.cm.pow_const 2).ennreal_ofReal] at h
  filter_upwards [h] with z hz
  exact projected_variance D C.R _ _ (fun hc ↦ hz (ENNReal.ofReal_ne_zero_iff.mpr
    (sq_pos_iff.mpr hc)))

def calibratedWeight (D : Data d r) (R : Rows d) (p : (ℝ × ℝ) × Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal ((A D R p.1.1 p.1.2 p.2)^2)

/-- The density is computed on the actual joint occupation of the
price and factor, then its time-price marginal is taken. -/
theorem calibration_measure (C : Coupling M N) :
    ((jointOccupation C.S D.T C.X C.Y).withDensity (calibratedWeight D C.R)).fst =
      M.weighted := by
  let := C.rows.1
  let := finite_marketOcc M
  have hm : Measurable (calibratedWeight D C.R) :=
    ((C.diffusionBorel.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).pow_const 2).ennreal_ofReal
  ext s hs
  rw [C.rows.2, Measure.fst_apply hs, withDensity_apply _ (measurable_fst hs),
    Market.weighted, withDensity_apply _ hs, ← lintegral_indicator (measurable_fst hs),
    ← joint_section_lintegral M.occupationMeasure C.R hm hs]
  exact lintegral_congr_ae (ae_restrict_of_ae (calibration_rows C))

end LSV.BernsteinGrid
