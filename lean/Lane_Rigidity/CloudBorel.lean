/-
Sections 6–7. Measurability both globally and before any completion.
For s < t ≤ b, only the initial state and the cloud history through
t are used. The actual endpoint is obtained by the exact recursion.
-/
module

public import Lane_Rigidity.CloudJumps
public import PaperLib.Probability.SkorokhodSpace.Cylindrical

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped unitInterval ENNReal

namespace LSV.CloudPath
open BernsteinGrid Arrows GridStop RateControl.Dyadic

variable {N n l : ℕ} {s t : I} {Ω : Type*}

variable {m : MeasurableSpace Ω} {k : Ω → Node N} {z : Ω → Block.Cloud N}

theorem history_read (hs : s ≤ t) (hk : Measurable k)
    (hz : @Measurable Ω (Block.Cloud N) m (history Prod.fst t) z) :
    Measurable (fun ω => Block.atNode (k ω) (z ω) s) := by
  have hm (i : Node N) : Measurable[history Prod.fst t]
      (fun u : Block.Cloud N => Block.atNode i u s) :=
    (Arrows.visible_node measurable_fst (Block.update_meas N) i s).mono
      ((history Prod.fst).mono (show (s:ℝ) ≤ t from hs)) le_rfl
  let _ : MeasurableSpace (Block.Cloud N) := history Prod.fst t
  have h : Measurable (fun p : Block.Cloud N × Node N => Block.atNode p.2 p.1 s) :=
    measurable_from_prod_countable_left hm
  exact h.comp (hz.prodMk hk)

theorem safe_history (hs : s ≤ t) (hk : Measurable k)
    (hz : @Measurable Ω (Block.Cloud N) m (history Prod.fst t) z) :
    Measurable (fun ω => safe s (k ω) (z ω) t) :=
  Measurable.ite (measurableSet_eq_fun (history_read hs hk hz) hk)
    (history_read le_rfl hk hz) hk

variable (U : ℕ → Ω → Node N) (Z : ℕ → Ω → Block.Cloud N)

theorem eval (hl : l < 2^(n+1))
    (ht : t ∈ Ioc (boundary n l) (boundary n (l+1)))
    (hU : ∀ ω, U (l+1) ω = Block.atNode (U l ω) (Z l ω) (boundary n (l+1)))
    (hu : Measurable (U l))
    (hz : @Measurable Ω (Block.Cloud N) m (history Prod.fst t) (Z l)) :
    Measurable (fun ω => chain n U Z ω t) := by
  have hi : Measurable (fun i : Node N => site N i) := measurable_of_countable _
  rcases ht.2.eq_or_lt with rfl|hb
  · have he : (fun ω => chain n U Z ω (boundary n (l+1))) =
        (fun ω => site N (Block.atNode (U l ω) (Z l ω) (boundary n (l+1)))) := by
      funext ω
      rw [at_boundary U Z ω hl,hU]
    rw [he]
    exact hi.comp (history_read le_rfl hu hz)
  · have he : (fun ω => chain n U Z ω t) =
        (fun ω => site N (safe (boundary n l) (U l ω) (Z l ω) t)) := by
      funext ω
      exact congrArg (fun i : Node N => site N i)
        (state_inside U Z ω hl ⟨ht.1.le,hb⟩)
    rw [he]
    exact hi.comp (safe_history ht.1.le hu hz)

theorem eval_zero (n : ℕ) (h : Measurable (U 0)) :
    Measurable (fun ω => chain n U Z ω 0) := by
  simp_rw [at_zero]
  exact (measurable_of_countable (fun i : Node N => site N i)).comp h

theorem eval_all (n : ℕ) (hU : ∀ l, Measurable (U l)) (hZ : ∀ l, Measurable (Z l)) (t : I) :
    Measurable (fun ω => chain n U Z ω t) := by
  have hz : @Measurable Ω (Block.Cloud N) m (history Prod.fst t) (Z (index n t)) :=
    (hZ _).mono le_rfl ((history Prod.fst).le _)
  exact (measurable_of_countable (fun i : Node N => site N i)).comp
    (safe_history (delayed_le n t) (hU _) hz)

theorem measurable_chain (n : ℕ) (hU : ∀ l, Measurable (U l)) (hZ : ∀ l, Measurable (Z l)) :
    Measurable (chain n U Z) := by
  have he : SkorokhodD01.instMeasurableSpace = SkorokhodD01.cylindricalMeasurableSpace :=
    SkorokhodD01.instMeasurableSpace_eq_cylindricalMeasurableSpace
  rw [measurable_iff_comap_le,he,SkorokhodD01.cylindricalMeasurableSpace_def,MeasurableSpace.comap_iSup]
  apply iSup_le
  intro t
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (eval_all U Z n hU hZ t)

theorem adapted (ℱ : Filtration I m)
    (hU : ∀ l < 2^(n+1), ∀ ω, U (l+1) ω =
      Block.atNode (U l ω) (Z l ω) (boundary n (l+1)))
    (hu : ∀ l < 2^(n+1), Measurable[ℱ (boundary n l)] (U l))
    (hz : ∀ l < 2^(n+1), ∀ t ∈ Ioc (boundary n l) (boundary n (l+1)),
      @Measurable Ω (Block.Cloud N) (ℱ t) (history Prod.fst t) (Z l)) (t : I) :
    Measurable[ℱ t] (fun ω => chain n U Z ω t) := by
  rcases (show 0 ≤ t from bot_le).eq_or_lt with rfl|ht
  · apply eval_zero
    have hm := hu 0 (by positivity)
    rw [zero_boundary] at hm
    exact hm
  obtain ⟨i,hi,h⟩ := existing n ht
  have hm := (cell_iff hi t).mpr h
  exact eval U Z hi hm (hU i hi) ((hu i hi).mono (ℱ.mono hm.1.le) le_rfl) (hz i hi t hm)

end LSV.CloudPath
