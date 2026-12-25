module

public import Lane_Product.BCFExtension
public import Lane_Product.RawBridge

@[expose] public section

/-!
# §8. First kernel convergence from the retained joint path law.

We use the fixed exogenous marginal for the time-step approximation,
then the reference transfer for a continuous approximation to α. Only
the occupation and its weighted projection occur at the limit.
-/
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal unitInterval BoundedContinuousFunction
namespace LSV.ProductMeasure.Spread
open BernsteinGrid RateControl GridStop RigidityGrid

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [SecondCountableTopology Z] {R : RateControl.Reference}
  {ν : ProbabilityMeasure (SkorokhodD01 × Z)}
  {Q₀ : ProbabilityMeasure Z} {f : ℝ × Z → ℝ} {r : ST → ℝ}

variable {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
  {P : (j : ℕ) → Measure (Ω j)} [∀ j, IsProbabilityMeasure (P j)]
  {n : ℕ → ℕ} {X : (j : ℕ) → Ω j → SkorokhodD01} {Y : (j : ℕ) → Ω j → Z}
  {K : (j : ℕ) → Ω j × ℝ → Node (n j)} {A U : (j : ℕ) → Ω j × ℝ → ℝ}
  {rj : ℕ → ST → ℝ} {fj : ℕ → ℝ × Z → ℝ}

theorem five_costs {x y z w a b c e d : ℝ}
    (h₁ : |x-y| ≤ a+(b+c)) (h₂ : |y-z| < e/6) (h₃ : |w-z| ≤ d)
    (ha : a < e/6) (hb : b < d+e/6) (hc : c ≤ e/6) (hd : d ≤ e/6) :
    |x-w| < e := by
  rw [abs_sub_comm] at h₃
  linarith only [h₁,h₂,h₃,ha,hb,hc,hd,abs_sub_le x y w,abs_sub_le y z w]

theorem raw_weak_star (hfp : WeakFP 1 R.q R.L) (hn : ∀ j, 2 ≤ n j)
    (hl : Tendsto n atTop atTop)
    (hlim : ContinuousLimit (fun t => R.q t) Q₀ (fun j => jointLaw (P j) (X j) (Y j)) ν)
    (hX : ∀ j, Measurable (X j)) (hY : ∀ j, Measurable (Y j))
    (hK : ∀ j, Measurable (K j)) (hU : ∀ j, Measurable (U j))
    (hp : ∀ j, ∀ t : I, ∀ᵐ w ∂P j, X j w t = U j (w,t))
    (hs : ∀ j w, U j w = site (n j) (K j w).val)
    (hA : ∀ j, Integrable (A j) ((P j).prod dt₁)) (hb : ∀ j, R.Rows (P j) (n j) (U j) (A j))
    (hc : ∀ j, Charged (P j) 1 R.L (K j ∘ Prod.swap) (A j ∘ Prod.swap)
      (mark (Y j) (fj j)) (rj j))
    (hf : UnitRow f) (hfj : ∀ j, UnitRow (fj j)) (hr : UnitRow r) (hrj : ∀ j, UnitRow (rj j))
    (hj : Tendsto (fun j => ∫ x, |fj j x - f x| ∂onTime 1 (Q₀ : Measure Z)) atTop (𝓝 0))
    (ho : Projected 1 Dyadic.time ν R.law f r) :
    RowWeakStar (refFlux R) rj r := by
  apply RowWeakStar.of_bcf hrj hr
  intro g hg
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' : 0 < ε / 6 := by positivity
  obtain ⟨k,_,hk⟩ := RateApprox.exists_rate_test R he'
  let δ := (ε / 6) / (‖k‖+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ * ‖k‖ ≤ ε/6 := by
    have h₀ : 0 < ‖k‖ + 1 := by positivity
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq ?_
    exact div_mul_cancel₀ _ h₀.ne'
  have hn' (j) : 0 < n j := lt_of_lt_of_le (by decide) (hn j)
  have hc' := testPath_limit (R:=R) hlim hf hfj hj (g * testBC k)
  filter_upwards [avg_close hn' hl g hδ,Metric.tendsto_nhds.mp hc' _ he',
      (mesh_tendsto (R:=R) hfp hn hl).eventually (gt_mem_nhds he'),
      (loss_tendsto R hn' hl k).eventually
        (gt_mem_nhds (lt_add_of_pos_right (rateError R k) he'))] with j hj' hj'' hm hu
  rw [Real.dist_eq] at hj'' ⊢
  exact five_costs (raw_cost (R:=R) hfp (hn' j) (hX j) (hY j) (hK j) (hU j)
    (hp j) (hs j) (hA j) (hb j) (hc j) (hfj j) (hrj j) hg k hδ.le hj')
    hj'' (testPath_target (R:=R) hf hr ho hg k) hm hu hd hk

end LSV.ProductMeasure.Spread
