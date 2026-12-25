/- Auxiliary result from the checked rigidity development.
   Auxiliary lemma for size-bias rigidity. -/
/-
The auxiliary rigidity argument, equation (4.2). Weights on τ ⊗ τ are transported from finite
measures before any integrals are split. In particular neither finiteness
of τ nor integrability of v under R is needed.
-/
module

public import Lane_Rigidity.RowDensity
public import Lane_Rigidity.SingularPair
public import Lane_Rigidity.Laplace

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace LSV.Rigidity
variable {α : Type*} [MeasurableSpace α]

theorem product_change_density (τ R PiLaw : Measure α) [SFinite τ]
    {r q : α → ℝ} (hr : Measurable r) (hq : Measurable q)
    (hr₀ : ∀ x, 0 ≤ r x) (hq₀ : ∀ x, 0 ≤ q x)
    (hR : R = τ.withDensity (density r)) (hPiLaw : PiLaw = τ.withDensity (density q))
    {F : α × α → ℝ} (hi : Integrable F (R.prod PiLaw)) :
    Integrable (fun p => r p.1 * q p.2 * F p) (τ.prod τ) ∧
    (∫ p, r p.1 * q p.2 * F p ∂τ.prod τ) = ∫ p, F p ∂R.prod PiLaw := by
  let D := fun p : α × α => density r p.1 * density q p.2
  have hm : Measurable D :=
    (hr.ennreal_ofReal.comp measurable_fst).mul (hq.ennreal_ofReal.comp measurable_snd)
  have ht : ∀ᵐ p ∂τ.prod τ, D p < ∞ :=
    Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have he : R.prod PiLaw = (τ.prod τ).withDensity D := by
    rw [hR,hPiLaw]
    exact prod_withDensity hr.ennreal_ofReal hq.ennreal_ofReal
  have hh (p : α × α) : (D p).toReal = r p.1 * q p.2 := by
    unfold D density
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hr₀ _), ENNReal.toReal_ofReal (hq₀ _)]
  rw [he, integrable_withDensity_iff_integrable_smul' hm ht] at hi
  rw [he, integral_withDensity_eq_integral_toReal_smul hm ht]
  simp_rw [hh, smul_eq_mul] at hi ⊢
  exact ⟨hi,trivial⟩

omit [MeasurableSpace α] in
theorem cauchy_bound {v f : α → ℝ} (hp : ∀ x, 0 < v x)
    {B l : ℝ} (hl : 0 < l) (hb : ∀ x, |f x| ≤ B)
    (hs : ∀ x, f x ≠ 0 → l ≤ v x) (p : α × α) :
    |f p.1 * f p.2 / (v p.1 + v p.2)| ≤ B^2 / l := by
  have hv : 0 < v p.1 + v p.2 := add_pos (hp _) (hp _)
  by_cases he : f p.1 = 0
  · simpa [he] using div_nonneg (sq_nonneg B) hl.le
  rw [abs_div, abs_of_pos hv, abs_mul, sq]
  exact div_le_div₀ (mul_self_nonneg B)
    (mul_le_mul (hb _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (hb p.1)))
    hl ((hs p.1 he).trans (le_add_of_nonneg_right (hp _).le))

theorem cauchy_integrable (μ : Measure (α × α)) [IsFiniteMeasure μ]
    {v f : α → ℝ} (hp : ∀ x, 0 < v x) (hv : Measurable v) (hf : Measurable f)
    {B l : ℝ} (hl : 0 < l) (hb : ∀ x, |f x| ≤ B)
    (hs : ∀ x, f x ≠ 0 → l ≤ v x) :
    Integrable (fun p => f p.1 * f p.2 / (v p.1 + v p.2)) μ := by
  have hm : Measurable (fun p : α × α => f p.1 * f p.2 / (v p.1 + v p.2)) := by fun_prop
  apply Integrable.of_bound hm.aestronglyMeasurable (B^2 / l)
  exact Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]
    exact cauchy_bound hp hl hb hs p

omit [MeasurableSpace α] in
theorem kernel_square_bound {v a φ : α → ℝ} (hv : ∀ x, 0 < v x)
    (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) {B : ℝ} (hφ : ∀ x, |φ x| ≤ B) (p : α × α) :
    ‖kernel v a p * (φ p.1 * φ p.2)‖ ≤ B * B := by
  have h := kernel_bound hv ha p
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h.1, abs_mul]
  exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h.2).trans
    (mul_le_mul (hφ _) (hφ _) (abs_nonneg _) ((abs_nonneg _).trans (hφ p.1)))

/-- The positive rank-one term and (4.2) on a compact level interval. -/
theorem kernel_psd_compact (τ R PiLaw : Measure α) [SFinite τ]
    [IsProbabilityMeasure R] [IsProbabilityMeasure PiLaw]
    {v a : α → ℝ} (hv : ∀ x, 0 < v x) (hm : Measurable v)
    (ha : Measurable a) (hb : ∀ x, 0 ≤ a x ∧ a x ≤ 1)
    (hR : R = τ.withDensity (density (reciprocalPart v a)))
    (hPiLaw : PiLaw = τ.withDensity (density a))
    (hJ : ∀ f : α → ℝ, Measurable f → (∃ B, ∀ x, |f x| ≤ B) →
      (∃ l : ℝ, 0 < l ∧ ∀ x, f x ≠ 0 → l ≤ v x) →
      0 ≤ ∫ p, f p.1 * f p.2 / (v p.1 + v p.2) ∂R.prod PiLaw)
    {φ : α → ℝ} (hφ : Measurable φ) {B l b : ℝ} (hB : 0 ≤ B)
    (hφb : ∀ x, |φ x| ≤ B) (hl : 0 < l) (hb' : 0 < b)
    (hs : ∀ x, φ x ≠ 0 → l ≤ v x ∧ v x ≤ b) :
    0 ≤ ∫ p, kernel v a p * (φ p.1 * φ p.2) ∂(R+PiLaw).prod (R+PiLaw) := by
  let κ := R+PiLaw
  let r := reciprocalPart v a
  let d := fun x => r x + a x
  have hr : Measurable r := (measurable_const.sub ha).div hm
  have h₀ (x : α) : 0 ≤ r x := div_nonneg (sub_nonneg.mpr (hb x).2) (hv x).le
  have hd := hr.add ha
  have hd₀ (x : α) : 0 ≤ d x := add_nonneg (h₀ _) (hb _).1
  have hκ : κ = τ.withDensity (density d) := by
    have he : density d = density r + density a := by
      funext x
      exact ENNReal.ofReal_add (h₀ _) (hb _).1
    unfold κ
    have ha' : Measurable (density a) := ha.ennreal_ofReal
    rw [he,withDensity_add_right _ ha']
    exact congrArg₂ (· + ·) hR hPiLaw
  let f := fun x => v x * d x * φ x
  have hf : Measurable f := (hm.mul hd).mul hφ
  have hfs (x : α) (hx : f x ≠ 0) : φ x ≠ 0 :=
    fun he => hx (by simp [f,he])
  have hfₗ (x : α) (hx : f x ≠ 0) : l ≤ v x := (hs x (hfs x hx)).1
  have hfB (x : α) : |f x| ≤ (1+b)*B := by
    by_cases he : f x = 0
    · rw [he,abs_zero]
      exact mul_nonneg (add_nonneg zero_le_one hb'.le) hB
    have hd' : v x * d x ≤ 1+b := by
      unfold d r reciprocalPart
      rw [mul_add, mul_div_cancel₀ _ (hv x).ne']
      exact add_le_add (sub_le_self _ (hb x).1)
        ((mul_le_of_le_one_right (hv x).le (hb x).2).trans (hs x (hfs x he)).2)
    unfold f
    rw [abs_mul,abs_of_nonneg (mul_nonneg (hv x).le (hd₀ x))]
    exact mul_le_mul hd' (hφb _) (abs_nonneg _) (add_nonneg zero_le_one hb'.le)
  have hJ' := hJ f hf ⟨_,hfB⟩ ⟨l,hl,hfₗ⟩
  let C := fun p : α × α => f p.1 * f p.2 / (v p.1 + v p.2)
  let W := fun p : α × α => kernel v a p * (φ p.1 * φ p.2)
  let A := fun x => a x * φ x
  have hWm : Measurable W := (kernel_measurable hm ha).mul
    ((hφ.comp measurable_fst).mul (hφ.comp measurable_snd))
  have hWi : Integrable W (κ.prod κ) := Integrable.of_bound hWm.aestronglyMeasurable
    (B*B) (Eventually.of_forall (kernel_square_bound hv hb hφb))
  have hAi : Integrable A κ := by
    apply Integrable.of_bound (ha.mul hφ).aestronglyMeasurable B
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_nonneg (hb x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb x).2).trans (hφb _)
  have hCi : Integrable C (R.prod PiLaw) := cauchy_integrable _ hv hm hf hl hfB hfₗ
  obtain ⟨iW,eW⟩ := product_change_density τ κ κ hd hd hd₀ hd₀ hκ hκ hWi
  obtain ⟨iA,eA⟩ := product_change_density τ κ κ hd hd hd₀ hd₀ hκ hκ (hAi.mul_prod hAi)
  obtain ⟨iC,eC⟩ := product_change_density τ R PiLaw hr ha h₀ (fun x => (hb x).1) hR hPiLaw hCi
  let U := fun p : α × α => r p.1 * a p.2 * C p
  have he (p : α × α) :
      d p.1 * d p.2 * W p = U p + U p.swap +
        d p.1 * d p.2 * (A p.1 * A p.2) := by
    rcases p with ⟨x,y⟩
    change d x * d y * (K (v x) (v y) (a x) (a y) * (φ x * φ y)) =
      r x * a y * (f x * f y / (v x + v y)) + r y * a x * (f y * f x / (v y + v x)) +
      d x * d y * (A x * A y)
    have hk := eq_4_2 (hv x) (hv y) (a x) (a y)
    rw [eq_sub_iff_add_eq] at hk
    symm at hk
    rw [hk, add_comm (v y) (v x)]
    unfold f A r reciprocalPart
    ring
  have he' := integral_congr_ae (μ := τ.prod τ) (Eventually.of_forall he)
  change Integrable U (τ.prod τ) at iC
  change (∫ p, U p ∂τ.prod τ) = ∫ p, C p ∂R.prod PiLaw at eC
  change Integrable (fun p : α × α => d p.1 * d p.2 * (A p.1 * A p.2)) (τ.prod τ) at iA
  change (∫ p, d p.1 * d p.2 * W p ∂τ.prod τ) = ∫ p, W p ∂κ.prod κ at eW
  change (∫ p, d p.1 * d p.2 * (A p.1 * A p.2) ∂τ.prod τ) =
    ∫ p, A p.1 * A p.2 ∂κ.prod κ at eA
  rw [integral_add (f := fun p : α × α => U p + U p.swap) (iC.add iC.swap) iA,
    integral_add (g := fun p : α × α => U p.swap) iC iC.swap, integral_prod_swap U,
    eW,eC,eA,integral_prod_mul] at he'
  change 0 ≤ ∫ p, W p ∂κ.prod κ
  rw [he']
  exact add_nonneg (add_nonneg hJ' hJ') (mul_self_nonneg _)

/-- Exhaust the positive levels, not the underlying probability space. -/
theorem kernel_psd (τ R PiLaw : Measure α) [SFinite τ]
    [IsProbabilityMeasure R] [IsProbabilityMeasure PiLaw]
    {v a : α → ℝ} (hv : ∀ x, 0 < v x) (hm : Measurable v)
    (ha : Measurable a) (hb : ∀ x, 0 ≤ a x ∧ a x ≤ 1)
    (hR : R = τ.withDensity (density (reciprocalPart v a)))
    (hPiLaw : PiLaw = τ.withDensity (density a))
    (hJ : ∀ f : α → ℝ, Measurable f → (∃ B, ∀ x, |f x| ≤ B) →
      (∃ l : ℝ, 0 < l ∧ ∀ x, f x ≠ 0 → l ≤ v x) →
      0 ≤ ∫ p, f p.1 * f p.2 / (v p.1 + v p.2) ∂R.prod PiLaw)
    (φ : α → ℝ) (hφ : Measurable φ) (hbφ : ∃ B, ∀ x, |φ x| ≤ B) :
    0 ≤ ∫ p, kernel v a p * (φ p.1 * φ p.2) ∂(R+PiLaw).prod (R+PiLaw) := by
  classical
  obtain ⟨B,hB⟩ := hbφ
  let κ := R+PiLaw
  let s := fun n : ℕ => {x | 1/((n:ℝ)+1) ≤ v x ∧ v x ≤ (n:ℝ)+1}
  let ψ := fun n => (s n).indicator φ
  have hs (n : ℕ) : MeasurableSet (s n) :=
    (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
  have hmψ (n : ℕ) : Measurable (ψ n) := hφ.indicator (hs n)
  have hψ (n : ℕ) (x : α) : |ψ n x| ≤ |B| := by
    by_cases he : x ∈ s n
    · rw [show ψ n x = φ x from indicator_of_mem he _]
      exact (hB _).trans (le_abs_self _)
    · rw [show ψ n x = 0 from indicator_of_notMem he _,abs_zero]
      exact abs_nonneg _
  let W := fun (f : α → ℝ) (p : α × α) => kernel v a p * (f p.1 * f p.2)
  have hpos (n : ℕ) : 0 ≤ ∫ p, W (ψ n) p ∂κ.prod κ := by
    apply kernel_psd_compact τ R PiLaw hv hm ha hb hR hPiLaw hJ (hmψ n) (abs_nonneg B)
      (hψ n) (l := 1/((n:ℝ)+1)) (b := (n:ℝ)+1) (by positivity) (by positivity)
    intro x hx
    change x ∈ s n
    by_contra he
    exact hx (indicator_of_notMem he _)
  have he (x : α) : ∀ᶠ n in atTop, ψ n x = φ x := by
    have h₁ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (hv x))
    have h₂ : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    filter_upwards [h₁,h₂.eventually (eventually_ge_atTop (v x))] with n hn hn'
    exact indicator_of_mem (show x ∈ s n from ⟨le_of_lt hn,hn'⟩) _
  have hconv : ∀ᵐ p ∂κ.prod κ, Tendsto (fun n => W (ψ n) p) atTop (𝓝 (W φ p)) := by
    refine Eventually.of_forall fun p => tendsto_const_nhds.congr' ?_
    filter_upwards [he p.1,he p.2] with n h₁ h₂
    simp [W,h₁,h₂]
  have hw (n : ℕ) : Measurable (W (ψ n)) := (kernel_measurable hm ha).mul
    (((hmψ n).comp measurable_fst).mul ((hmψ n).comp measurable_snd))
  have hh := tendsto_integral_of_dominated_convergence
    (fun _ => |B| * |B|) (fun n => (hw n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (kernel_square_bound hv hb (hψ n))) hconv
  exact ge_of_tendsto' hh hpos

end LSV.Rigidity
