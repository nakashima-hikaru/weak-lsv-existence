module

public import LSV.BernsteinFlux
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# §5. The grid equations from the weak forward equation in §2
-/

noncomputable section
open MeasureTheory Set
namespace LSV.BernsteinGrid

theorem bern_smooth (n : ℕ) (f : ℕ → ℝ) : ContDiff ℝ 2 (fun x ↦ bern n x f) := by
  induction n generalizing f with
  | zero => exact contDiff_const
  | succ n ih =>
    exact ((contDiff_const.sub contDiff_id).mul (ih f)).add (contDiff_id.mul (ih (shift f)))

/-- The §2 forward equation tested on globally twice continuously differentiable
functions, a subclass of the allowed tests. -/
def WeakFP (T : ℝ) (q : ℝ → ProbabilityMeasure ℝ) (L : ℝ → Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ContDiff ℝ 2 f →
    AbsolutelyContinuousOnInterval (fun t ↦ ∫ u, f u ∂(q t : Measure ℝ)) 0 T ∧
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      HasDerivAt (fun s ↦ ∫ u, f u ∂(q s : Measure ℝ)) (∫ u, gen f u ∂L t) t

variable {q : ℝ → ProbabilityMeasure ℝ} {L : ℝ → Measure ℝ} {T : ℝ}

theorem gridref (hfp : WeakFP T q L)
    (hl : ∀ᵐ t ∂volume.restrict (Ioc 0 T), IsFiniteMeasure (L t) ∧
      ∀ᵐ u ∂L t, u ∈ Icc (0:ℝ) 1)
    {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N) :
    AbsolutelyContinuousOnInterval (fun t ↦ mass (q t) N k) 0 T ∧
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      HasDerivAt (fun s ↦ mass (q s) N k) (J (L t) N (k+1) - J (L t) N k) t := by
  obtain ⟨hac,hd⟩ := hfp (fun u ↦ bin N u k) (bern_smooth N (single k))
  refine ⟨hac, ?_⟩
  filter_upwards [hd,hl] with t ht hLt
  let := hLt.1
  rw [← flux_reference hLt.2 hN hk]
  exact ht

theorem gridpositive (hfp : WeakFP T q L) (ht : 0 ≤ T)
    (hq : ∀ t ∈ Icc 0 T, ∀ᵐ u ∂(q t : Measure ℝ), u ∈ Ioo (0:ℝ) 1)
    (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ k ≤ N, ∀ t ∈ Icc 0 T, c ≤ mass (q t) N k := by
  have hv (k : ℕ) (hk : k ≤ N) :
      ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc 0 T, c ≤ mass (q t) N k := by
    have h : ContinuousOn (fun t ↦ mass (q t) N k) (Icc 0 T) :=
      ((hfp _ (bern_smooth N (single k))).1.uniformContinuousOn.continuousOn).mono
        Icc_subset_uIcc
    obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht) h
    exact ⟨_, mass_pos (hq s hs) hk, fun t h' ↦ hm h'⟩
  have hfin (S : Finset ℕ) : ∃ c : ℝ, 0 < c ∧
      ∀ k ∈ S, k ≤ N → ∀ t ∈ Icc 0 T, c ≤ mass (q t) N k := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨c,hc,hc'⟩ := ih
      by_cases hk : i ≤ N
      · obtain ⟨b,hb,hb'⟩ := hv i hk
        refine ⟨min b c, lt_min hb hc, ?_⟩
        intro k hkk hkn t htt
        rcases Finset.mem_insert.1 hkk with rfl|hmem
        · exact (min_le_left _ _).trans (hb' t htt)
        · exact (min_le_right _ _).trans (hc' k hmem hkn t htt)
      · refine ⟨c,hc,?_⟩
        intro k hkk hkn
        rcases Finset.mem_insert.1 hkk with rfl|hmem
        · contradiction
        · exact hc' k hmem hkn
  obtain ⟨c,hc,hc'⟩ := hfin (Finset.range (N+1))
  exact ⟨c,hc,fun k hk ↦ hc' k (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) hk⟩

end LSV.BernsteinGrid
