module

public import Lane_Product.PathGrid
public import Lane_Flux.Reference
public import LSV.LagCells

@[expose] public section

/-!
# §8. Conditioning and coarse time slabs.

The disintegration property is expressed as equality of two weighted
measures, before any decomposition of the (possibly singular) occupation.
-/
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal unitInterval
namespace LSV.ProductMeasure
open BernsteinGrid Forward

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] {z : Z → ℝ} {f : ℝ × Z → ℝ}
  {V : ProbabilityMeasure (SkorokhodD01 × Z)}
  {time : ℝ → I} {T : ℝ} {A : Set ℝ} {q : Measure Point} {r : Point → ℝ}

abbrev jointTime (T : ℝ) (V : ProbabilityMeasure (SkorokhodD01 × Z)) :=
  (timeVol T).prod (V : Measure (SkorokhodD01 × Z))

def timeBase (x : ℝ × SkorokhodD01 × Z) := (x.1,x.2.2)
def timePrice (time : ℝ → I) (x : ℝ × SkorokhodD01 × Z) := (x.1,evalPath time x)

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem timeBase_meas : Measurable (timeBase (Z := Z)) :=
  measurable_fst.prodMk measurable_snd.snd

omit [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
theorem timePrice_meas (ht : Measurable time) : Measurable (timePrice (Z := Z) time) :=
  measurable_fst.prodMk (measurable_evalPath ht)

def Projected (T : ℝ) (time : ℝ → I) (V : ProbabilityMeasure (SkorokhodD01 × Z))
    (q : Measure Point) (f : ℝ × Z → ℝ) (r : Point → ℝ) :=
  weighted q r = (weighted (jointTime T V) (f ∘ timeBase)).map (timePrice time)

omit [BorelSpace Z] in
theorem Projected.slab (h : Projected T time V q f r) (ht : Measurable time)
    (hz : UnitRow z) (ha : A ⊆ Ioc 0 T) (he : ∀ b ∈ A, ∀ y, f (b,y) = z y) :
    LabelOccupation time V hz q r A := by
  intro t s _ hs
  have hn : Ioc t s ⊆ Ioc 0 T := Ioc_subset_Icc_self.trans (hs.trans ha)
  have hm : MeasurableSet (strip t s) := measurableSet_Ioc.prod MeasurableSet.univ
  have hp : (timePrice (Z := Z) time) ⁻¹' strip t s = Ioc t s ×ˢ univ := by
    ext x
    simp [timePrice,strip]
  change (weighted q r).restrict (strip t s) = _
  rw [h,Measure.restrict_map (timePrice_meas ht) hm,hp,weighted,
    restrict_withDensity (measurableSet_Ioc.prod MeasurableSet.univ),jointTime,
    ← Measure.restrict_prod_eq_prod_univ,timeVol,Measure.restrict_restrict_of_subset hn]
  unfold occupation
  apply congrArg (fun m : Measure (ℝ × SkorokhodD01 × Z) => m.map (timePrice time))
  change _ = (volume.restrict (Ioc t s)).prod
    ((V : Measure (SkorokhodD01 × Z)).withDensity (fun w => ENNReal.ofReal (z w.2)))
  rw [prod_withDensity_right hz.snd.measurable.ennreal_ofReal]
  apply withDensity_congr_ae
  have ha' : ∀ᵐ x ∂(volume.restrict (Ioc t s)).prod (V : Measure (SkorokhodD01 × Z)),
      x.1 ∈ Ioc t s :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ha'] with x hx
  exact congrArg ENNReal.ofReal (he x.1 (hs (Ioc_subset_Icc_self hx)) x.2.2)

def openCell (T : ℝ) (n : ℕ) (i : Fin (2^n)) :=
  Ioo ((i.val:ℝ)*Lag.mesh T n) (((i.val:ℝ)+1)*Lag.mesh T n)

theorem openCell_time (hT : 0 ≤ T) (n : ℕ) (i : Fin (2^n)) :
    openCell T n i ⊆ Ioc 0 T := by
  rw [← Lag.domain T n]
  exact (Ioo_subset_Ioc_self.trans
    (Lag.subset (show 0 ≤ Lag.mesh T n by unfold Lag.mesh; positivity) i.isLt))

theorem openCell_cover (hT : 0 ≤ T) (n : ℕ) :
    ∀ᵐ t ∂timeVol T, ∃ i : Fin (2^n), t ∈ openCell T n i := by
  have hm (i : ℕ) : ∀ᵐ t ∂timeVol T, t ≠ ((i:ℝ)+1)*Lag.mesh T n := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  filter_upwards [ae_all_iff.mpr hm,ae_restrict_mem measurableSet_Ioc] with t ht ha
  rw [← Lag.domain T n] at ha
  obtain ⟨k,hk,hb⟩ := Lag.cover (show 0 ≤ Lag.mesh T n by unfold Lag.mesh; positivity) _ ha
  exact ⟨⟨k,hk⟩,hb.1,hb.2.lt_of_ne (ht k)⟩

end LSV.ProductMeasure
