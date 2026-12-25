/- Forward-window auxiliary proof.
   Its use in the main proof is restricted to the upper bound for the narrowly continuous
   cumulative functions in §8, not to the full Radon assertion in §3. -/
/-
Lemma 3.1, output from integrated weak equations. As in the actual
applications in §3.2, the spatial primitive is a CDF (extended constantly
outside the reference interval). The equations are needed only on local
windows. All singular mass stays in the centring until the last limit.
-/
module

public import Lane_Product.Legacy.StripEstimate

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace LSV.ProductMeasure.Forward
open Smoothing

def square (S : Point → ℝ) (p : Point) (h d s : ℝ) :=
  sample h p.2 (fun y => (S (s,y)-tangentLine S p d y)^2)

def Centered (S g V b : Point → ℝ) (ν : Measure Point) (p : Point) (h : ℝ) : Prop :=
  ∀ d : ℝ,
    (∫ q in region p h, spatial h p.2 q.2 * g q) -
    V p * (∫ q in region p h, spatial h p.2 q.2 ∂ν) -
    d *((∫ q in region p h, spatial h p.2 q.2 * V q) - h^2 * V p)
    ≤ (square S p h d p.1 - square S p h d (finish p h))/2 +
        remainder S V b p d h

variable {S g V b N : Point → ℝ} {ν ξ : Measure Point} {p : Point}
  {h : ℕ → ℝ} {C d ε : ℝ}

theorem center_scale (hs : Cumulative S) (iv : Integrable V) (ib : Integrable b)
    (hp : ∀ i, 0 < h i) (ht : Tendsto h atTop (𝓝 0)) (i : ℕ)
    (hc : 0 < C) (hb : Size C (h i)) (hshift : Shifted S V b p (h i))
    (hj : Centered S g V b ν p (h i)) (hε : 0 < ε) (hf : Fit S p d (h i) ε) :
    (middle h hp ht).avg g i p - V p * smooth ν ((middle h hp ht).K i) p -
      d*((middle h hp ht).avg V i p - V p) ≤
      ε^2/2 + 2*C*(4*|d|+ε+6*C*(box h hp ht 3 (by norm_num)).err V b h i p) *
        (box h hp ht 1 zero_lt_one).err V b h i p := by
  have hy : 0 ≤ square S p (h i) d (finish p (h i)) :=
    integral_nonneg (fun _ => mul_nonneg (spatial_pos (hp i) _ _) (sq_nonneg _))
  have hk := energy (hp i) hy (hs.energy_bound (hp i) hf)
  have hr := quantitative hs iv ib hp ht i hc hb hshift hε hf
  apply le_trans _ (add_le_add hk hr)
  have e := hj d
  rw [← mid_average hp ht i p g,← mid_average hp ht i p V,
    ← mid_measure hp ht i p ν] at e
  have hh := hp i
  field_simp
  unfold square at e ⊢
  linarith only [e]

theorem windows_local (hs : Cumulative S) (iv : Integrable V) (ib : Integrable b)
    (hp : ∀ i, 0 < h i) (ht : Tendsto h atTop (𝓝 0))
    (htest : ∀ᶠ i in atTop, Shifted S V b p (h i) ∧ Centered S g V b ν p (h i))
    {s : ℕ → ℕ} (hm : StrictMono s)
    (hg : Tendsto (fun i => (middle h hp ht).avg g (s i) p) atTop (𝓝 (g p)))
    (hn : Tendsto (fun i => smooth ν ((middle h hp ht).K (s i)) p) atTop (𝓝 (N p)))
    (hv : Tendsto (fun i => (middle h hp ht).avg V (s i) p) atTop (𝓝 (V p)))
    (ha : Tendsto (fun i => (box h hp ht 3 (by norm_num)).err V b h (s i) p) atTop (𝓝 0))
    (hb : Tendsto (fun i => (box h hp ht 1 zero_lt_one).err V b h (s i) p) atTop (𝓝 0)) :
    Windows S g N V p := by
  obtain ⟨C,hc,hC⟩ := spatial_bounds
  have hl := ht.comp hm.tendsto_atTop
  refine ⟨h ∘ s,_,_,_,_,_,C,fun i => hp (s i),hl,hg,hn,hv,ha,hb,?_⟩
  intro d ε hε
  filter_upwards [hm.tendsto_atTop.eventually htest] with i hi
  obtain ⟨hshift,hj⟩ := hi
  exact fun hf => center_scale hs iv ib hp ht (s i) hc (hC _ (hp (s i))) hshift hj hε hf

/-- One-sided conclusion on a rectangle, from the two integrated tests. -/
theorem selected_product_bound [IsFiniteMeasure ξ] {I J : Set ℝ}
    (hs : Cumulative S)
    (hg : Measurable g) (ig : Integrable g)
    (hv : Measurable V) (iv : Integrable V)
    (hb : Measurable b) (ib : Integrable b)
    (hn : Measurable N) (in₀ : Integrable N) (nn : ∀ x, 0 ≤ N x)
    (hx : (volume : Measure Point).MutuallySingular ξ)
    (hp : ∀ i, 0 < h i) (ht : Tendsto h atTop (𝓝 0))
    (htest : ∀ᵐ p ∂(volume : Measure Point).restrict (I ×ˢ J),
      ∀ᶠ i in atTop, Shifted S V b p (h i) ∧ Centered S g V b (density volume N + ξ) p (h i)) :
    ∀ᵐ p ∂(volume : Measure Point).restrict (I ×ˢ J), g p ≤ N p * V p := by
  obtain ⟨s,hm,ha⟩ := (middle h hp ht).forward_extraction (box h hp ht 1 zero_lt_one)
    (box h hp ht 3 (by norm_num)) hg ig hv iv hb ib hn in₀ nn hx ht
  have hw : ∀ᵐ p ∂(volume : Measure Point).restrict (I ×ˢ J), Windows S g N V p := by
    filter_upwards [htest,ae_restrict_of_ae ha] with p htp he
    exact windows_local hs iv ib hp ht htp hm he.1 he.2.1 he.2.2.1 he.2.2.2.1 he.2.2.2.2
  change ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict (I ×ˢ J), _ at hw ⊢
  rw [← Measure.prod_restrict] at hw ⊢
  exact one_sided_of_windows (Eventually.of_forall hs.monotone) hg hn hv hw

theorem integrated_product_bound [IsFiniteMeasure ξ] {I J : Set ℝ}
    (hs : Cumulative S)
    (hg : Measurable g) (ig : Integrable g)
    (hv : Measurable V) (iv : Integrable V)
    (hb : Measurable b) (ib : Integrable b)
    (hn : Measurable N) (in₀ : Integrable N) (nn : ∀ x, 0 ≤ N x)
    (hx : (volume : Measure Point).MutuallySingular ξ)
    (htest : ∀ᵐ p ∂(volume : Measure Point).restrict (I ×ˢ J),
      ∃ r : ℝ, 0 < r ∧ ∀ α : ℝ, 0 < α → α < r →
      Shifted S V b p α ∧ Centered S g V b (density volume N + ξ) p α) :
    ∀ᵐ p ∂(volume : Measure Point).restrict (I ×ˢ J), g p ≤ N p * V p := by
  let h : ℕ → ℝ := fun i => 1/((i : ℝ)+1)
  have hp (i : ℕ) : 0 < h i := by unfold h; positivity
  have ht : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine selected_product_bound hs hg ig hv iv hb ib hn in₀ nn hx hp ht ?_
  filter_upwards [htest] with p hq
  obtain ⟨r,hr,hf⟩ := hq
  exact (ht.eventually (gt_mem_nhds hr)).mono fun i hi => hf _ (hp i) hi

end LSV.ProductMeasure.Forward
