/-
The statement of Theorem 1.1. Nothing here postulates the
existence of a coupling. Time-dependent maps are extended to all real times;
the equations, paths and hypotheses only concern the finite horizon.

For Borel coefficients even a bounded integrand may not be determined by its
values on dyadic times. Here we use preceding-interval averages to define
Itô sums and take limits in probability. Section 8.4 of the paper samples
continuous approximants at left endpoints.
-/
module

public import LSV.ItoSums
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Process.Filtration

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace LSV.Statement

abbrev Vec (d : ℕ) := Fin d → ℝ

/-- The three probability spaces (two inputs and one output) need not agree. -/
structure Basis where
  Ω : Type
  meas : MeasurableSpace Ω
  P : @Measure Ω meas
  prob : IsProbabilityMeasure P
  F : Filtration ℝ meas

attribute [instance] Basis.meas Basis.prob

abbrev Proc (S : Basis) (α : Type) := ℝ → S.Ω → α

/-- No integrability in expectation is imposed by this definition. -/
structure Paths {α : Type} [TopologicalSpace α] [MeasurableSpace α]
    (S : Basis) (T : ℝ) (U : Proc S α) (u₀ : α) : Prop where
  joint : Measurable (fun p : ℝ × S.Ω => U p.1 p.2)
  adapted : ∀ t ∈ Icc 0 T, Measurable[S.F t] (U t)
  starts : ∀ᵐ ω ∂S.P, U 0 ω = u₀
  paths : ∀ᵐ ω ∂S.P, ContinuousOn (fun t => U t ω) (Icc 0 T)

/-- Scalar centered Gaussian increments of variance rate v, independent of
the entire past, not only independent of the past of the coordinate. -/
def GaussianIncrements (S : Basis) (T v : ℝ) (U : Proc S ℝ) : Prop :=
  0 ≤ v ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
    ∀ E : Set S.Ω, MeasurableSet[S.F s] E →
    ∀ D : Set ℝ, MeasurableSet D →
      S.P (E ∩ {ω | U t ω - U s ω ∈ D}) =
        S.P E * gaussianReal 0 (Real.toNNReal ((t - s) * v)) D

def dot {r : ℕ} (u v : Vec r) : ℝ := ∑ j, u j * v j

def IsBrownian (S : Basis) (T : ℝ) (W : Proc S ℝ) : Prop :=
  Paths S T W 0 ∧ GaussianIncrements S T 1 W

def IsBrownianVec {r : ℕ} (S : Basis) (T : ℝ) (B : Proc S (Vec r)) : Prop :=
  Paths S T B 0 ∧ ∀ u, GaussianIncrements S T (dot u u)
    (fun t ω => dot u (B t ω))

/-- Joint projections encode the full covariance including |ρ| = 1.
The marginal Brownian clauses are repeated to simplify downstream use. -/
def IsJointBrownian {r : ℕ} (S : Basis) (T : ℝ) (ρ : Vec r)
    (W : Proc S ℝ) (B : Proc S (Vec r)) : Prop :=
  IsBrownian S T W ∧ IsBrownianVec S T B ∧
    ∀ (w : ℝ) (u : Vec r),
      GaussianIncrements S T (w^2 + 2*w*dot ρ u + dot u u)
        (fun t ω => w * W t ω + dot u (B t ω))

structure ScalarEquation (S : Basis) (T x₀ : ℝ) (X W H : Proc S ℝ) : Prop where
  paths : Paths S T X x₀
  finite : ∀ᵐ ω ∂S.P, Integrable (fun t => (H t ω)^2) (dt T)
  equation : ∀ t ∈ Icc 0 T,
    TendstoInMeasure S.P
      (fun n ω => itoSum (fun s => H s ω) (fun s => W s ω) t n)
      atTop (fun ω => X t ω - x₀ + (∫ s, (H s ω)^2 ∂dt t) / 2)

/-- Simultaneous Borel coefficients as opposed to merely separate
measurability in time and state. -/
structure Data (d r : ℕ) where
  hd : 0 < d
  hr : 0 < r
  T : ℝ
  hT : 0 < T
  x₀ : ℝ
  y₀ : Vec d
  ρ : Vec r
  corr : dot ρ ρ ≤ 1
  c : ℝ × ℝ → ℝ
  b : ℝ × Vec d → Vec d
  beta : ℝ × Vec d → Fin d → Fin r → ℝ
  G : ℝ × Vec d → ℝ
  cm : Measurable c
  bm : Measurable b
  betam : Measurable beta
  Gm : Measurable G
  c_nonneg : ∀ p, 0 ≤ c p
  G_nonneg : ∀ p, 0 ≤ G p

variable {d r : ℕ}

structure FactorEquation (D : Data d r) (S : Basis) (Y : Proc S (Vec d))
    (B : Proc S (Vec r)) : Prop where
  paths : Paths S D.T Y D.y₀
  drift : ∀ᵐ ω ∂S.P, ∀ i, Integrable (fun s => D.b (s, Y s ω) i) (dt D.T)
  diffusion : ∀ᵐ ω ∂S.P, ∀ i j,
    Integrable (fun s => (D.beta (s, Y s ω) i j)^2) (dt D.T)
  equation : ∀ t ∈ Icc 0 D.T, ∀ i,
    TendstoInMeasure S.P (fun n ω =>
      ∑ j : Fin r, itoSum (fun s => D.beta (s, Y s ω) i j)
        (fun s => B s ω j) t n) atTop
      (fun ω => Y t ω i - D.y₀ i - ∫ s, D.b (s, Y s ω) i ∂dt t)

structure Market (D : Data d r) where
  S : Basis
  X : Proc S ℝ
  W : Proc S ℝ
  noise : IsBrownian S D.T W
  equation : ScalarEquation S D.T D.x₀ X W (fun t ω => D.c (t, X t ω))

structure Factor (D : Data d r) where
  S : Basis
  Y : Proc S (Vec d)
  B : Proc S (Vec r)
  noise : IsBrownianVec S D.T B
  equation : FactorEquation D S Y B

variable {D : Data d r}

def Market.μ (M : Market D) (t : ℝ) : Measure ℝ := M.S.P.map (M.X t)
def Factor.η (N : Factor D) (t : ℝ) : Measure (Vec d) := N.S.P.map (N.Y t)

def Market.active (M : Market D) : Set ℝ :=
  {t | t ∈ Ioo 0 D.T ∧ 0 < ∫⁻ x, ENNReal.ofReal (D.c (t,x)^2) ∂M.μ t}

def A1 (M : Market D) (N : Factor D) : Prop :=
  ∀ᵐ t ∂volume.restrict M.active, N.η t {y | D.G (t,y) = 0} = 0

def A2 (M : Market D) (N : Factor D) : Prop :=
  ∃ γ : ℝ → ℝ, Measurable γ ∧ (∀ t ∈ M.active, 0 < γ t) ∧
    ∀ᵐ ω ∂N.S.P, (∫⁻ t in M.active, ENNReal.ofReal (γ t * D.G (t, N.Y t ω))) < ∞

/-- The row kernel has arguments (t,x), not a path prefix. -/
abbrev Rows (d : ℕ) := Kernel (ℝ × ℝ) (Vec d)

/-- Pushforwards of dt × P, with the same bracketing as the kernel product. -/
def occupation {α : Type} [MeasurableSpace α] (S : Basis) (T : ℝ) (X : Proc S α) :=
  ((dt T).prod S.P).map fun p => (p.1,X p.1 p.2)

def Market.occupationMeasure (M : Market D) := occupation M.S D.T M.X

def Factor.occupationMeasure (N : Factor D) := occupation N.S D.T N.Y

def jointOccupation (S : Basis) (T : ℝ) (X : Proc S ℝ) (Y : Proc S (Vec d)) :=
  ((dt T).prod S.P).map fun p => ((p.1,X p.1 p.2),Y p.1 p.2)

/-- Equation (1.5), equality as Borel measures, not just a.e. integral notation. -/
def Splits (M : Market D) (S : Basis) (X : Proc S ℝ)
    (Y : Proc S (Vec d)) (R : Rows d) : Prop :=
  IsMarkovKernel R ∧ jointOccupation S D.T X Y = M.occupationMeasure ⊗ₘ R

def Market.weighted (M : Market D) : Measure (ℝ × ℝ) :=
  M.occupationMeasure.withDensity fun z => ENNReal.ofReal (D.c z ^ 2)

def m (D : Data d r) (R : Rows d) (t x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (D.G (t,y)) ∂R (t,x)

/-- Inactive rows carry no integrability requirement. -/
def ActiveRows (M : Market D) (R : Rows d) : Prop :=
  ∀ᵐ p ∂(dt D.T).prod M.S.P,
    D.c (p.1,M.X p.1 p.2) ≠ 0 →
      0 < m D R p.1 (M.X p.1 p.2) ∧ m D R p.1 (M.X p.1 p.2) < ∞

def ValidRows (M : Market D) (R : Rows d) : Prop :=
  ∀ᵐ z ∂M.weighted, 0 < m D R z.1 z.2 ∧ m D R z.1 z.2 < ∞

/-- .toReal sends ∞ to zero and division by zero is zero. -/
def A (D : Data d r) (R : Rows d) (t x : ℝ) (y : Vec d) : ℝ :=
  D.c (t,x) * Real.sqrt (D.G (t,y) / (m D R t x).toReal)

def ForwardMartingale (S : Basis) (T : ℝ) (X : Proc S ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, Integrable (fun ω => Real.exp (X t ω)) S.P) ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∀ E : Set S.Ω, MeasurableSet[S.F s] E →
        (∫ ω in E, Real.exp (X s ω) ∂S.P) = ∫ ω in E, Real.exp (X t ω) ∂S.P

/-- Path laws use continuous paths and the uniform topology, allowing
  a harmless change on the event of discontinuous sample paths. -/
abbrev InputPath (d r : ℕ) (T : ℝ) := C(Icc 0 T, Vec d × Vec r)

def Represents (S : Basis) (T : ℝ) (Y : Proc S (Vec d)) (B : Proc S (Vec r))
    (Z : S.Ω → InputPath d r T) : Prop :=
  Measurable Z ∧ ∀ᵐ ω ∂S.P, ∀ t : Icc 0 T, Z ω t = (Y t.val ω,B t.val ω)

def SameInputLaw (N : Factor D) (S : Basis)
    (Y : Proc S (Vec d)) (B : Proc S (Vec r)) : Prop :=
  ∃ (Z : S.Ω → InputPath d r D.T) (Z₀ : N.S.Ω → InputPath d r D.T),
    Represents S D.T Y B Z ∧ Represents N.S D.T N.Y N.B Z₀ ∧
    S.P.map Z = N.S.P.map Z₀

/-- The conclusion of the main theorem; each input is a *specified* weak
solution, and equality of marginal laws is required at every time. -/
structure Coupling (M : Market D) (N : Factor D) where
  S : Basis
  X : Proc S ℝ
  Y : Proc S (Vec d)
  W : Proc S ℝ
  B : Proc S (Vec r)
  R : Rows d
  rows : Splits M S X Y R
  valid : ValidRows M R
  meanBorel : Measurable (fun z : ℝ × ℝ => m D R z.1 z.2)
  diffusionBorel : Measurable (fun z : ℝ × ℝ × Vec d => A D R z.1 z.2.1 z.2.2)
  prescribed : SameInputLaw N S Y B
  noise : IsJointBrownian S D.T D.ρ W B
  price : ScalarEquation S D.T D.x₀ X W (fun t ω => A D R t (X t ω) (Y t ω))
  factor : FactorEquation D S Y B
  marginals : ∀ t ∈ Icc 0 D.T, S.P.map (X t) = M.μ t ∧ S.P.map (Y t) = N.η t
  martingale : ForwardMartingale S D.T X ↔ ForwardMartingale M.S D.T M.X

/-- Statement of the main theorem; proved in LSV.MainTheorem. -/
def Theorem1_1 : Prop :=
  ∀ (d r : ℕ) (D : Data d r) (M : Market D) (N : Factor D),
    A1 M N → A2 M N → Nonempty (Coupling M N)

end LSV.Statement
