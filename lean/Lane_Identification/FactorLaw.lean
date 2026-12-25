module

public import Lane_Identification.LocalAverages
public import LSV.PathLaw

@[expose] public section

/-!
# Transfer of the factor equation from the prescribed path law

No conditional independence from future price observations is asserted.
The equation uses bounded-horizon lagged sums and is therefore a property
of the full joint (factor, factor-driver) path law. Brownian independence
from the limiting past is supplied separately.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LSV.Statement
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal

namespace LSV.Identification

variable {S : Basis} {d r : ℕ} {D : Data d r} {Y : Proc S (Vec d)} {B : Proc S (Vec r)}
  {Z : S.Ω → InputPath d r D.T}

def cutTime (D : Data d r) (t : ℝ) : Icc (0:ℝ) D.T :=
  ⟨min (max t 0) D.T,le_min (le_max_right _ _) D.hT.le,min_le_right _ _⟩

def pathPair (D : Data d r) (z : InputPath d r D.T) (s : ℝ) :=
  z (cutTime D s)

lemma pathPair_joint (D : Data d r) :
    Continuous (Function.uncurry (pathPair D)) := by
  have hc : Continuous (cutTime D) :=
    ((continuous_id.max continuous_const).min continuous_const).subtype_mk _
  exact continuous_fst.eval (hc.comp continuous_snd)

lemma pathPair_agrees (h : Represents S D.T Y B Z) :
    ∀ᵐ ω ∂S.P, ∀ t ∈ Icc 0 D.T, pathPair D (Z ω) t = (Y t ω,B t ω) := by
  filter_upwards [h.2] with ω hh t ht
  have he : cutTime D t = ⟨t,ht⟩ := Subtype.ext (by
    simp [cutTime,max_eq_left ht.1,min_eq_left ht.2])
  unfold pathPair
  rw [he]
  exact hh ⟨t,ht⟩

lemma pathPair_mem (h : Represents S D.T Y B Z)
    {f : ℝ × Vec d → ℝ} (hf : Measurable f) :
    (∀ᵐ ω ∂S.P, Integrable (fun t => f (t,Y t ω)) (dt D.T)) ↔
      ∀ᵐ z ∂S.P.map Z, Integrable (fun t => f (t,(pathPair D z t).1)) (dt D.T) := by
  have hm : MeasurableSet {z | Integrable (fun t => f (t,(pathPair D z t).1)) (dt D.T)} := by
    unfold dt
    exact _root_.measurableSet_integrable (f := fun z t => f (t,(pathPair D z t).1))
      (hf.comp (measurable_snd.prodMk (pathPair_joint D).measurable.fst)).stronglyMeasurable
  rw [ae_map_iff h.1.aemeasurable hm]
  apply eventually_congr
  filter_upwards [pathPair_agrees h] with ω hω
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [hω t ⟨ht.1.le,ht.2⟩]

def pathRHS (D : Data d r) (t : ℝ) (i : Fin d) (z : InputPath d r D.T) : ℝ :=
  (pathPair D z t).1 i - D.y₀ i - ∫ s, D.b (s,(pathPair D z s).1) i ∂dt t

def pathLHS (D : Data d r) (t : ℝ) (i : Fin d) (n : ℕ) (z : InputPath d r D.T) : ℝ :=
  ∑ j : Fin r, itoSum (fun s => D.beta (s,(pathPair D z s).1) i j)
    (fun s => (pathPair D z s).2 j) t n

lemma pathRHS_meas (D : Data d r) (t : ℝ) (i : Fin d) :
    Measurable (pathRHS D t i) := by
  have hm := (pathPair_joint D).measurable
  have hc := (measurable_pi_apply i).comp
    (D.bm.comp (measurable_snd.prodMk hm.fst))
  unfold pathRHS dt
  exact (((measurable_pi_apply i).comp (hm.comp
    (measurable_id.prodMk measurable_const)).fst).sub measurable_const).sub
    hc.stronglyMeasurable.integral_prod_right'.measurable

lemma pathLHS_meas (D : Data d r) (t : ℝ) (i : Fin d) (n : ℕ) :
    Measurable (pathLHS D t i n) := by
  have hm := (pathPair_joint D).measurable
  have hc := (measurable_pi_apply i).comp
    (D.betam.comp (measurable_snd.prodMk hm.fst))
  apply Finset.measurable_fun_sum
  intro j _
  have hg : Measurable (Function.uncurry (fun z s => D.beta (s,(pathPair D z s).1) i j)) :=
    (measurable_pi_apply j).comp hc
  have hb (u : ℝ) : Measurable (fun z => (pathPair D z u).2 j) :=
    (measurable_pi_apply j).comp ((hm.comp (measurable_id.prodMk measurable_const)).snd)
  unfold itoSum
  apply Finset.measurable_fun_sum
  intro k _
  exact (history_meas hg _ k).mul ((hb _).sub (hb _))

lemma pathPair_equation (h : Represents S D.T Y B Z)
    {t : ℝ} (ht : t ∈ Icc 0 D.T) (i : Fin d) :
    TendstoInMeasure S.P (fun n ω =>
      ∑ j : Fin r, itoSum (fun s => D.beta (s, Y s ω) i j)
        (fun s => B s ω j) t n) atTop
      (fun ω => Y t ω i - D.y₀ i - ∫ s, D.b (s, Y s ω) i ∂dt t) ↔
    TendstoInMeasure (S.P.map Z) (pathLHS D t i) atTop (pathRHS D t i) := by
  have he (ε : ℝ≥0∞) (n : ℕ) :
      S.P.map Z {z | ε ≤ edist (pathLHS D t i n z) (pathRHS D t i z)} =
      S.P {ω | ε ≤ edist (∑ j : Fin r, itoSum (fun s => D.beta (s,Y s ω) i j)
        (fun s => B s ω j) t n) (Y t ω i - D.y₀ i - ∫ s, D.b (s,Y s ω) i ∂dt t)} := by
    rw [Measure.map_apply h.1 (measurableSet_le measurable_const
      ((pathLHS_meas D t i n).edist (pathRHS_meas D t i)))]
    apply measure_congr
    filter_upwards [pathPair_agrees h] with ω hω
    have hh (s : ℝ) (hs : s ∈ Icc 0 t) := hω s ⟨hs.1,hs.2.trans ht.2⟩
    have h1 : pathLHS D t i n (Z ω) = ∑ j : Fin r, itoSum (fun s => D.beta (s,Y s ω) i j)
        (fun s => B s ω j) t n := by
      refine Finset.sum_congr rfl fun j _ => itoSum_congr ht.1 ?_ ?_ n
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [hh s ⟨hs.1.le,hs.2⟩]
      intro s hs
      exact congrArg (fun p => p.2 j) (hh s hs)
    have h2 : pathRHS D t i (Z ω) = Y t ω i - D.y₀ i - ∫ s, D.b (s,Y s ω) i ∂dt t := by
      unfold pathRHS
      rw [hω t ht]
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [hh s ⟨hs.1.le,hs.2⟩]
    simp only [mem_preimage,mem_ofPred_eq,h1,h2]
  simp only [TendstoInMeasure,he]

/-- Equality of the joint path laws suffices to recover the whole factor
equation in lagged-sum semantics on the resulting basis, once the adapted
paths are given. -/
theorem factor_of_input_law {N : Factor D}
    (hy : Paths S D.T Y D.y₀) (hl : SameInputLaw N S Y B) :
    FactorEquation D S Y B := by
  obtain ⟨Z,Z₀,hz,hz₀,he⟩ := hl
  refine ⟨hy,ae_all_iff.mpr fun i => ?_,ae_all_iff.mpr
    fun i => ae_all_iff.mpr fun j => ?_,fun t ht i => ?_⟩
  · have hm : Measurable (fun p => D.b p i) := (measurable_pi_apply i).comp D.bm
    apply (pathPair_mem hz hm).mpr
    rw [he]
    apply (pathPair_mem hz₀ hm).mp
    exact N.equation.drift.mono fun _ h => h i
  · have hm : Measurable (fun p => (D.beta p i j)^2) := ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp D.betam)).pow_const 2
    apply (pathPair_mem hz hm).mpr
    rw [he]
    apply (pathPair_mem hz₀ hm).mp
    exact N.equation.diffusion.mono fun _ h => h i j
  rw [pathPair_equation hz ht i,he,← pathPair_equation hz₀ ht i]
  exact N.equation.equation t ht i

end LSV.Identification
