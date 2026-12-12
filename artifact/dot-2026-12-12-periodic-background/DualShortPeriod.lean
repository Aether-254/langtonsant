import InitialInkPeriod
import TiltView

namespace LangtonsAnt.Wake
open Oblique.Tilt

def FiniteWhiteTrace (s : State) : Prop :=
  ∃ cells : List Point, ∀ n : Nat,
    s.board (run s n).pos=false → (run s n).pos∈cells

def EventuallyOppositeStandard (s : State) : Prop := EventuallyStandard (oppositeView s)

private theorem opp_run (s : State) (n : Nat) :
    run (oppositeView s) n=oppositeView (run s n) := view_run true s n

theorem opposite_highway {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) :
    HighwayFrom (oppositeView s) T P (mirror v) := by
  intro n hn
  obtain ⟨hp,hd⟩ := h n hn
  rw [opp_run,opp_run]
  refine ⟨?_,by simp only [oppositeView,hd]⟩
  change mirror (run s (n+P)).pos =
    addPoint (mirror (run s n).pos) (mirror v)
  rw [hp]
  apply Prod.ext <;> simp [mirror,addPoint,Int.neg_add]

theorem white_trace_iff_opposite_ink (s : State) :
    FiniteWhiteTrace s ↔ FiniteInitialTrace (oppositeView s) := by
  constructor
  · rintro ⟨xs,hx⟩
    refine ⟨xs.map mirror,?_⟩
    intro n hn
    rw [opp_run] at hn ⊢
    simp only [oppositeView,mirror_mirror,Bool.not_eq_true'] at hn
    exact List.mem_map.2 ⟨_,hx n hn,rfl⟩
  · rintro ⟨xs,hx⟩
    refine ⟨xs.map mirror,?_⟩
    intro n hn
    have hr : (oppositeView s).board (run (oppositeView s) n).pos=true := by
      rw [opp_run]
      simp only [oppositeView,mirror_mirror,hn,Bool.not_false]
    have hm := hx n hr
    rw [opp_run] at hm
    refine List.mem_map.2 ⟨(oppositeView (run s n)).pos,hm,?_⟩
    simp [oppositeView]

theorem period_below_126_of_finite_white_trace {s : State} {T P : Nat} {v : Point}
    (hf : FiniteWhiteTrace s) (hp : 0<P) (hP : P<126) (h : HighwayFrom s T P v) :
    P=104 ∧ EventuallyOppositeStandard s :=
  period_below_126_of_finite_trace ((white_trace_iff_opposite_ink s).1 hf) hp hP
    (opposite_highway h)

theorem period_below_126_of_finite_holes {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport (fun p => !s.board p)) (hp : 0<P) (hP : P<126)
    (h : HighwayFrom s T P v) :
    P=104 ∧ EventuallyOppositeStandard s := by
  obtain ⟨xs,hx⟩ := hf
  apply period_below_126_of_finite_white_trace ⟨xs,?_⟩ hp hP h
  intro n hn
  apply hx
  simp [hn]

theorem nondual_short_needs_new_white {s : State} {T P : Nat} {v : Point}
    (hp : 0<P) (hP : P<126) (h : HighwayFrom s T P v)
    (hn : P≠104 ∨ ¬EventuallyOppositeStandard s)
    (U : Nat) (A : List Point) :
    ∃ i≥U, s.board (run s i).pos=false ∧ (run s i).pos∉A ∧
      ∀ j<i, (run s j).pos≠(run s i).pos := by
  obtain ⟨i,hi,hb,ha,hfirst⟩ :=
    nonstandard_short_needs_new_black hp hP (opposite_highway h) hn U (A.map mirror)
  rw [opp_run] at hb ha
  simp only [oppositeView,mirror_mirror,Bool.not_eq_true'] at hb
  refine ⟨i,hi,hb,?_,?_⟩
  · intro hm
    exact ha (List.mem_map.2 ⟨_,hm,rfl⟩)
  · intro j hj he
    apply hfirst j hj
    rw [opp_run,opp_run]
    simp only [oppositeView,he]

/-- A short period different from 104 needs first reads of *both*
initial colors arbitrarily late, away from any finite set. -/
theorem non104_short_needs_both_colors {s : State} {T P : Nat} {v : Point}
    (hp : 0<P) (hP : P<126) (hn : P≠104) (h : HighwayFrom s T P v)
    (U : Nat) (A : List Point) (c : Bool) :
    ∃ i≥U, s.board (run s i).pos=c ∧ (run s i).pos∉A ∧
      ∀ j<i, (run s j).pos≠(run s i).pos := by
  cases c
  · exact nondual_short_needs_new_white hp hP h (.inl hn) U A
  · exact nonstandard_short_needs_new_black hp hP h (.inl hn) U A

#print axioms opposite_highway
#print axioms white_trace_iff_opposite_ink
#print axioms period_below_126_of_finite_holes
#print axioms non104_short_needs_both_colors

end LangtonsAnt.Wake
