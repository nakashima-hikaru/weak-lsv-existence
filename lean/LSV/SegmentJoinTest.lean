module

public import LSV.ArrowMartingale

@[expose] public section

/-! # Passing a conditional balance through a current observation. -/

noncomputable section
open MeasureTheory Set Filter MeasurableSpace
namespace LSV.Glue
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}

def both (b c : MeasurableSpace Ω) : Set (Set Ω) :=
  {s | ∃ A B, MeasurableSet[b] A ∧ MeasurableSet[c] B ∧ s = A ∩ B}

omit m in
theorem both_gen (b c : MeasurableSpace Ω) : b ⊔ c = generateFrom (both b c) := by
  apply le_antisymm
  · apply sup_le
    · intro A ha
      exact measurableSet_generateFrom ⟨A,univ,ha,@MeasurableSet.univ _ c,(inter_univ A).symm⟩
    · intro B hb
      exact measurableSet_generateFrom ⟨univ,B,@MeasurableSet.univ _ b,hb,(univ_inter B).symm⟩
  · apply generateFrom_le
    rintro _ ⟨A,B,hA,hB,rfl⟩
    have mA : MeasurableSet[b ⊔ c] A := (show b ≤ b ⊔ c from le_sup_left) A hA
    have mB : MeasurableSet[b ⊔ c] B := (show c ≤ b ⊔ c from le_sup_right) B hB
    exact mA.inter mB

omit m in
theorem both_pi (b c : MeasurableSpace Ω) : IsPiSystem (both b c) := by
  rintro _ ⟨A,B,hA,hB,rfl⟩ _ ⟨C,D,hC,hD,rfl⟩ _
  exact ⟨A ∩ C,B ∩ D,hA.inter hC,hB.inter hD,by ext; simp; tauto⟩

theorem join_test {b c : MeasurableSpace Ω} (hb : b ≤ m) (hc : c ≤ m)
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (h : ∀ A B : Set Ω, MeasurableSet[b] A → MeasurableSet[c] B →
      (∫ ω in A ∩ B, f ω ∂P) = ∫ ω in A ∩ B, g ω ∂P)
    (S : Set Ω) (hs : MeasurableSet[b ⊔ c] S) :
    (∫ ω in S, f ω ∂P) = ∫ ω in S, g ω ∂P := by
  have htop : b ⊔ c ≤ m := sup_le hb hc
  have hu : (∫ ω, f ω ∂P) = ∫ ω, g ω ∂P := by
    simpa using h univ univ (@MeasurableSet.univ _ b) (@MeasurableSet.univ _ c)
  induction S, hs using MeasurableSpace.induction_on_inter (both_gen b c) (both_pi b c) with
  | empty => simp
  | basic _ hs =>
    rcases hs with ⟨A,B,hA,hB,rfl⟩
    exact h _ _ hA hB
  | compl S hS ih => rw [setIntegral_compl (htop _ hS) hf,setIntegral_compl (htop _ hS) hg,hu,ih]
  | iUnion S hd hm ih =>
    rw [integral_iUnion (fun n ↦ htop _ (hm n)) hd hf.integrableOn,
      integral_iUnion (fun n ↦ htop _ (hm n)) hd hg.integrableOn]
    exact tsum_congr ih

end LSV.Glue
