/- Forward-window auxiliary proof.
   Its use in the main proof is restricted to the upper bound for the narrowly continuous
   cumulative functions in §8, not to the full Radon assertion in §3. -/
/-
Lemma 3.1: all centred volume averages and the average of the
possibly singular spatial derivative converge along one common extraction.
The Haar argument is valid for the anisotropic one-sided kernels.
-/
module

public import Lane_Product.Legacy.Convolution

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace LSV.ProductMeasure.Smoothing
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

structure Approx (ν : Measure X) where
  seq : ℕ → X → ℝ
  limit : X → ℝ
  converges : TendstoInMeasure ν seq atTop limit

def Approx.At (a : Approx ν) (s : ℕ → ℕ) (x : X) :=
  Tendsto (fun i => a.seq (s i) x) atTop (𝓝 (a.limit x))

theorem common (l : List (Approx ν)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ x ∂ν, ∀ a ∈ l, a.At s x := by
  induction l with
  | nil => exact ⟨id,strictMono_id,Eventually.of_forall fun _ => by simp⟩
  | cons a l ih =>
    obtain ⟨s,hs,ha⟩ := ih
    obtain ⟨t,ht,hb⟩ := (a.converges.comp hs.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨s ∘ t,hs.comp ht,?_⟩
    filter_upwards [ha,hb] with x hx hx'
    intro b hb
    rcases List.mem_cons.mp hb with he|he
    · subst b
      exact hx'
    · exact (hx b he).comp ht.tendsto_atTop

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure E}
  [μ.IsAddRightInvariant] [SFinite μ]
  [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]
  {f : E → ℝ}
namespace Mollifier
variable (k : Mollifier μ)

def avg (f : E → ℝ) (j : ℕ) : E → ℝ := smooth (density μ (k.K j)) f

def osc (f : E → ℝ) (j : ℕ) (p : E) : ℝ :=
  ∫ t, ‖f (p-t)-f p‖ ∂density μ (k.K j)

theorem avg_limit (hm : Measurable f) (hf : Integrable f μ) :
    TendstoInMeasure μ (k.avg f) atTop f := by
  let : ∀ j, IsProbabilityMeasure (density μ (k.K j)) := k.probability
  exact in_measure_of_L1 (fun j =>
    (translation_joint (density μ (k.K j)) hm hf).integral_prod_left.sub hf)
    (smooth_L1 k.taper hm hf)

theorem osc_limit (hm : Measurable f) (hf : Integrable f μ) :
    TendstoInMeasure μ (k.osc f) atTop (fun _ => 0) := by
  let : ∀ j, IsProbabilityMeasure (density μ (k.K j)) := k.probability
  refine in_measure_of_L1 (fun j =>
    (translation_difference (density μ (k.K j)) hm hf).integral_prod_left.sub
      (integrable_zero _ _ _)) ?_
  have he (j : ℕ) (x : E) : 0 ≤ k.osc f j x :=
    integral_nonneg fun _ => norm_nonneg _
  simp_rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg (he _ _)]
  exact averaged_oscillation k.taper hm hf

/-- The enlarged uniform box also suffices for the smaller box at a
constant factor, but we retain both averages with the constants in (3.4). -/
def err (V b : E → ℝ) (h : ℕ → ℝ) (j : ℕ) (p : E) :=
  k.osc V j p + h j * k.avg (fun y => ‖b y‖) j p

variable [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  [ProperSpace E] {ξ : Measure E} [IsFiniteMeasure ξ] [ξ.InnerRegularCompactLTTop]
  {g V b N : E → ℝ}

theorem forward_extraction (small large : Mollifier μ)
    (hg : Measurable g) (ig : Integrable g μ)
    (hv : Measurable V) (iv : Integrable V μ)
    (hb : Measurable b) (ib : Integrable b μ)
    (hn : Measurable N) (in₀ : Integrable N μ) (nn : ∀ x, 0 ≤ N x)
    (hs : μ.MutuallySingular ξ)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ p ∂μ,
      Tendsto (fun i => k.avg g (s i) p) atTop (𝓝 (g p)) ∧
      Tendsto (fun i => smooth (density μ N + ξ) (k.K (s i)) p) atTop (𝓝 (N p)) ∧
      Tendsto (fun i => k.avg V (s i) p) atTop (𝓝 (V p)) ∧
      Tendsto (fun i => large.err V b h (s i) p) atTop (𝓝 0) ∧
      Tendsto (fun i => small.err V b h (s i) p) atTop (𝓝 0) := by
  let ag : Approx μ := ⟨_,_,k.avg_limit hg ig⟩
  let an : Approx μ := ⟨_,_,k.convolution hs hn in₀ nn⟩
  let av : Approx μ := ⟨_,_,k.avg_limit hv iv⟩
  let o (u : Mollifier μ) : Approx μ := ⟨_,_,u.osc_limit hv iv⟩
  let r (u : Mollifier μ) : Approx μ := ⟨_,_,u.avg_limit hb.norm ib.norm⟩
  obtain ⟨s,hm,ha⟩ := common [ag,an,av,o large,r large,o small,r small]
  refine ⟨s,hm,?_⟩
  filter_upwards [ha] with p hp
  have hr (u : Mollifier μ) (ho : (o u).At s p) (hu : (r u).At s p) :
      Tendsto (fun i => u.err V b h (s i) p) atTop (𝓝 0) := by
    have hz := ho.add ((hh.comp hm.tendsto_atTop).mul hu)
    change Tendsto _ atTop (𝓝 (0 + 0 * ‖b p‖)) at hz
    rw [zero_mul,zero_add] at hz
    exact hz
  exact ⟨hp ag (by simp),hp an (by simp),hp av (by simp),
    hr large (hp _ (by simp)) (hp _ (by simp)),
    hr small (hp _ (by simp)) (hp _ (by simp))⟩

end Mollifier
end LSV.ProductMeasure.Smoothing
