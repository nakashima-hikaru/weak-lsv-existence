/-
Sections 1, 6, 8. Common convention for Lebesgue time, previous-interval
averages and the resulting path functional. The first block has value zero.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace LSV.Statement
def dt (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)

/-- Previous block average on a partition of [0,t]; initial block zero. -/
def meanBefore (H : ℝ → ℝ) (δ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else
    (∫ s in Ioc (((k : ℝ)-1)*δ) (k*δ), H s) / δ

/-- A path functional of integrand and driving Brownian motion. -/
def itoSum (H W : ℝ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  let δ := t / 2^n
  ∑ k ∈ Finset.range (2^n), meanBefore H δ k *
    (W (((k : ℝ)+1)*δ) - W (k*δ))

end LSV.Statement
