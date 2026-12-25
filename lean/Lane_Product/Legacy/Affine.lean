/- Forward-window auxiliary proof.
   Its use in the main proof is restricted to the upper bound for the narrowly continuous
   cumulative functions in §8, not to the full Radon assertion in §3. -/
/-
Lemma 3.1, passage from the original integrated tests to the affine
centering (3.2). Prove all integral identities without identifying the
slope with the density at this point.
-/
module

public import Lane_Product.Legacy.PrimitiveTests
public import Lane_Product.Legacy.Centered

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
namespace LSV.ProductMeasure.Forward
variable {S V b g : Point → ℝ} {ν : Measure Point}
  {k j : ℝ → ℝ} {h t s z : ℝ} {p : Point}

theorem spatial_rect_mass (hh : 0 < h) (p : Point) :
    (∫ q in region p h, spatial h p.2 q.2) = h^2 := by
  have hm : (∫ y in Icc (p.2-h) (p.2+h), spatial h p.2 y) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, spatial_mass hh p.2]
    intro y hy
    exact (spatial_small hh (le_of_not_ge fun hx => hy
      ⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hx).2]⟩)).1
  have H := setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun _ : ℝ => (1 : ℝ)) (spatial h p.2) (Ioc p.1 (finish p h)) (Icc (p.2-h) (p.2+h))
  rw [hm,mul_one,setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioc_of_le
    (by unfold finish; linarith [sq_nonneg h]),finish,add_sub_cancel_left] at H
  simpa only [one_mul] using! H

def aff (S : Point → ℝ) (p : Point) (h d : ℝ) (y : ℝ) :=
  tangentLine S p d y * spatial h p.2 y

theorem Cumulative.square_split (hs : Cumulative S) (hh : 0 < h) (p : Point) (d s : ℝ) :
    square S p h d s =
      mass (fun q => S q^2) (spatial h p.2) s - 2 * mass S (aff S p h d) s +
      sample h p.2 (fun y => tangentLine S p d y ^ 2) := by
  obtain ⟨B,hB⟩ := hs.bounded
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := p.2-h) (b := p.2+h)).exists_bound_of_continuousOn
    (line_cont S p d).continuousOn
  have ha (y : ℝ) (hy : |y-p.2| ≤ h) : |tangentLine S p d y| ≤ A := by
    rw [← Real.norm_eq_abs]
    exact hA y ⟨by linarith [(abs_le.mp hy).1],by linarith [(abs_le.mp hy).2]⟩
  have hm : Measurable (fun y => S (s,y)) :=
    hs.measurable.comp (measurable_const.prodMk measurable_id)
  have h₁ : Integrable (fun y => spatial h p.2 y * S (s,y)^2) := by
    apply sample_int (c := B^2) hh (hm.pow_const 2)
    intro y _
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB _) 2
  have h₂ : Integrable (fun y => aff S p h d y * S (s,y)) := by
    have H := sample_int (c := A*B) hh ((line_cont S p d).measurable.mul hm)
      (u := p.2) (fun y hy => by
        rw [Pi.mul_apply,abs_mul]
        exact mul_le_mul (ha y hy) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (ha y hy)))
    exact H.congr (Eventually.of_forall fun y => by dsimp [aff]; ring)
  have h₃ : Integrable (fun y => spatial h p.2 y * tangentLine S p d y^2) := by
    apply sample_int (c := A^2) hh ((line_cont S p d).measurable.pow_const 2)
    intro y hy
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha y hy) 2
  unfold square sample mass
  erw [← integral_const_mul,← integral_sub h₁ (h₂.const_mul 2),
    ← integral_add (h₁.sub (h₂.const_mul 2)) h₃]
  exact integral_congr_ae (Eventually.of_forall fun y => by dsimp [aff]; ring)

theorem Probe.translated_rate (q : Probe p.2 h k j)
    (iv : Integrable V) (ib : Integrable b) (z : ℝ) :
    IntegrableOn (fun w => -(V w-z)*j w.2 + b w*k w.2) (rect p s h) := by
  have hj : IntegrableOn (fun w => j w.2) (rect p s h) := slice_int q.cont
  have hr : IntegrableOn (rate V b k j) (rect p s h) := q.rate_int iv ib
  exact (hr.add (hj.const_mul z)).congr (Eventually.of_forall fun w => by dsimp [rate]; ring)

theorem center_remainder (hs : Cumulative S) (hh : 0 < h)
    (iv : Integrable V) (ib : Integrable b)
    (he : PrimitiveTest S V b p (finish p h) h)
    (hx : DerivativeTest S ν p (finish p h) h) (d : ℝ) :
    remainder S V b p d h =
      (∫ q in region p h, S q * rate V b (spatial h p.2) (slope h p.2) q) -
      V p * (∫ q in region p h, spatial h p.2 q.2 ∂ν) -
      (mass S (aff S p h d) (finish p h) - mass S (aff S p h d) p.1) -
      d * ((∫ q in region p h, spatial h p.2 q.2 * V q) - h^2 * V p) := by
  let μ := volume.restrict (region p h)
  let k := spatial h p.2
  let y := slope h p.2
  let j := fun t => d*k t + tangentLine S p d t*y t
  have hp := bump_probe hh p.2
  have ha : Probe p.2 h (aff S p h d) j := hp.line S p d
  have h₁ : Integrable (fun z => S z * rate V b k y z) μ := hs.mul (hp.rate_int iv ib)
  have h₂ : Integrable (fun z => S z * y z.2) μ := hs.mul (slice_int hp.cont)
  have h₃ : Integrable (fun w => -(V w-V p)*j w.2+b w*aff S p h d w.2) μ :=
    ha.translated_rate iv ib (V p)
  have h₄ : Integrable (fun w => k w.2*V w) μ :=
    slice_mul hp.continuous iv.integrableOn
  have h₅ : Integrable (fun w => k w.2) μ := slice_int hp.continuous
  erw [hx _ _ hp,he.subtract hh iv ib ha (V p),← spatial_rect_mass hh p,
    ← integral_mul_const,← integral_sub h₄ (h₅.mul_const (V p)),
    ← integral_const_mul d, mul_neg,sub_neg_eq_add,
    ← integral_const_mul (V p),← integral_add h₁ (h₂.const_mul (V p)),
    ← integral_sub (h₁.add (h₂.const_mul (V p))) h₃,
    ← integral_sub ((h₁.add (h₂.const_mul (V p))).sub h₃)
      ((h₄.sub (h₅.mul_const (V p))).const_mul d)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    dsimp [rate,flowRate,k,y,j,aff]
    ring)

theorem centered_of_integrated (hs : Cumulative S) (hh : 0 < h)
    (iv : Integrable V) (ib : Integrable b)
    (he : PrimitiveTest S V b p (finish p h) h)
    (hx : DerivativeTest S ν p (finish p h) h)
    (hg : ProductTest S g V b p (finish p h) h) :
    Centered S g V b ν p h := by
  intro d
  rw [center_remainder hs hh iv ib he hx d,hs.square_split hh,hs.square_split hh]
  have ht := hg _ _ (bump_probe hh p.2) (spatial_pos hh _)
  unfold region
  linarith only [ht]

end LSV.ProductMeasure.Forward
