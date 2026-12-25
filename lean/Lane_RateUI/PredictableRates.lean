module

public import Lane_RateUI.Left
public import Lane_RateUI.Observed

@[expose] public section

/-! A Borel decoder for the finite sites and labels. All four processes,
and the compensating integrands of §6, use the same predictable node. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval
namespace LSV.RateControl
open LSV.GridStop

open LSV.BernsteinGrid

open scoped Classical

variable {κ ι : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {N : ℕ} {R : Reference} {Ω : Type*} {m : MeasurableSpace Ω}
  {ℱ : Filtration I m} {X : Ω → SkorokhodD01}
  {V : I → Ω → ℝ}


def decode {α : Type*} (c : α → ℝ) (a : α) (x : ℝ) : α :=
  if h : ∃ b, c b = x then h.choose else a

lemma decode_meas {α : Type*} [MeasurableSpace α] [Countable α] (c : α → ℝ) (a : α) :
    Measurable (decode c a) := by
  apply (measurable_const (a:=a)).measurable_of_countable_ne
  apply (Set.countable_range c).mono
  intro x hx
  by_contra hn
  exact hx (by rw [decode,dite_eq_right (show ¬ ∃ b, c b = x from hn)])

lemma decode_mem {α : Type*} {c : α → ℝ} (a : α) {x : ℝ} (hx : x ∈ Set.range c) :
    c (decode c a x) = x := by
  have h : ∃ b, c b = x := hx
  rw [decode,dite_eq_left h]
  exact h.choose_spec

def readSite (N : ℕ) (x : ℝ) := decode (fun k : Node N => site N k) 0 x

lemma readSite_meas (N : ℕ) : Measurable (readSite N) := decode_meas _ _

lemma readSite_eq (hN : 0 < N) (k : Node N) : readSite N (site N k) = k := by
  have h : site N (readSite N (site N k)) = site N k :=
    decode_mem (c:=fun j : Node N => site N j) 0 ⟨k,rfl⟩
  apply Fin.ext
  have he := (div_left_inj₀ (show (N:ℝ) ≠ 0 by positivity)).1 h
  exact_mod_cast he

def current (N : ℕ) (X : Ω → SkorokhodD01) (t : I) (ω : Ω) :=
  readSite N (X ω t)

def prior (N : ℕ) (X : Ω → SkorokhodD01) (t : I) (ω : Ω) :=
  readSite N (Function.leftLim (X ω) t)

lemma prior_pred (N : ℕ) (ha : ∀ t, Measurable[ℱ t] (fun ω => X ω t)) :
    Measurable[ℱ.predictable] (Function.uncurry (prior N X)) :=
  (readSite_meas N).comp (Dyadic.path_left ha)

lemma prior_current (N : ℕ) (P : Measure Ω) (hx : Measurable X)
    (ha : ∀ t, Measurable[ℱ t] (fun ω => X ω t)) :
    ∀ᵐ p ∂P.prod dt₁, prior N X (Dyadic.time p.2) p.1 = current N X (Dyadic.time p.2) p.1 :=
  (Dyadic.left_ae_prod P hx ha).mono (fun _ h => congrArg (readSite N) h)

namespace Blocks

variable (G : Blocks R N κ ι)

def mark (G : Blocks R N κ ι) (V : I → Ω → ℝ) (t : I) (ω : Ω) :=
  decode (G.block t).v (G.block t).i₀ (V t ω)

omit [MeasurableSingletonClass ι] in
lemma mark_pred (hv : IsStronglyPredictable ℱ V) :
    Measurable[ℱ.predictable] (Function.uncurry (G.mark V)) := by
  have h : Measurable (fun p : κ × ℝ =>
      decode (G.segment p.1).v (G.segment p.1).i₀ p.2) :=
    measurable_from_prod_countable_right (fun j => decode_meas (G.segment j).v (G.segment j).i₀)
  exact h.comp ((G.measurable.comp (Dyadic.predict_time ℱ).subtype_val).prodMk hv.measurable)

def read (G : Blocks R N κ ι)
    (F : Block ι N → Node N → ι → ℝ → ℝ) (X : Ω → SkorokhodD01) (V : I → Ω → ℝ)
    (t : I) (ω : Ω) := F (G.block t) (prior N X t ω) (G.mark V t ω) t

theorem read_pred {F : Block ι N → Node N → ι → ℝ → ℝ}
    (hf : ∀ B k i, Measurable (F B k i))
    (ha : ∀ t, Measurable[ℱ t] (fun ω => X ω t)) (hv : IsStronglyPredictable ℱ V) :
    IsStronglyPredictable ℱ (G.read F X V) := by
  let T (p : (κ × Node N × ι) × ℝ) := F (G.segment p.1.1) p.1.2.1 p.1.2.2 p.2
  have h : Measurable T := measurable_from_prod_countable_right (fun j => hf (G.segment j.1) j.2.1 j.2.2)
  have ht := (Dyadic.predict_time ℱ).subtype_val
  have hn := (G.measurable.comp ht).prodMk ((prior_pred N ha).prodMk (G.mark_pred hv))
  exact (h.comp (hn.prodMk ht)).stronglyMeasurable

/-- The four rates are predictable for arbitrary Borel-in-time block coefficients. -/
theorem rates_pred
    (ha : ∀ t, Measurable[ℱ t] (fun ω => X ω t)) (hv : IsStronglyPredictable ℱ V) :
    IsStronglyPredictable ℱ (G.read Block.speed X V) ∧
    IsStronglyPredictable ℱ (G.read Block.quad X V) ∧
    IsStronglyPredictable ℱ (G.read Block.plus X V) ∧
    IsStronglyPredictable ℱ (G.read Block.minus X V) :=
  ⟨G.read_pred Block.speed_meas ha hv,
    G.read_pred (fun B k i => measurable_const.mul (B.speed_meas k i)) ha hv,
    G.read_pred Block.plus_meas ha hv,G.read_pred Block.minus_meas ha hv⟩

theorem integrands_pred (δ : ℝ) (ha : ∀ t, Measurable[ℱ t] (fun ω => X ω t))
    (hv : IsStronglyPredictable ℱ V) :
    IsStronglyPredictable ℱ
      (fun t ω => if δ ≤ G.read Block.quad X V t ω
        then (√(G.read Block.quad X V t ω))⁻¹ else 0) ∧
    IsStronglyPredictable ℱ
      (fun t ω => if G.read Block.quad X V t ω < δ then (1:ℝ) else 0) := by
  have hm := (G.rates_pred ha hv).2.1.measurable
  exact ⟨(Measurable.ite (measurableSet_le measurable_const hm)
    hm.sqrt.inv measurable_const).stronglyMeasurable,
    (Measurable.ite (measurableSet_lt hm measurable_const)
      measurable_const measurable_const).stronglyMeasurable⟩

end Blocks
end LSV.RateControl
