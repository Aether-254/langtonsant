import SignTraceLabels

/-!
# One repeated incident edge at a consecutive return

Edge i is directed from query i to query i+1. A positive visit index
is essential on the incoming side. No assumption on the first read
color, the initial support, or the existence of a periodic tail.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Edge

open Bilateral Bilateral.Active Limit.Interlace Limit.Interlace.Labels

variable {s z : State} {P T U V i j a b d n m k : Nat}

def node (s : State) (i : Nat) := (run s i).pos
def arc (s : State) (i : Nat) := (node s i,node s (i+1))

structure Again (s : State) (i j : Nat) : Prop where
  order : i<j
  same : arc s i=arc s j
  clear : ∀ k, i<k → k<j → arc s k≠arc s i

theorem ends : arc s i=arc s j ↔ node s i=node s j ∧ node s (i+1)=node s (j+1) :=
  Prod.mk.injEq .. |>.to_iff

theorem flipped (h : Next s i j) : readColor s j=(!readColor s i) := by
  change (run s j).board (run s j).pos=(!readColor s i)
  rw [←h.same]
  exact Bridge.inner h h.order (Nat.le_refl _)

theorem step_after (p : Point) (d e : Direction) (b : Bool)
    (ha : d.horizontal=e.horizontal) :
    move p (turn b d)=move p (turn (!b) e) ↔ d≠e := by
  cases b with
  | false => exact leave p d e ha
  | true => rw [eq_comm,ne_comm];exact leave p e d ha.symm

theorem incoming (h : Next s i j) (hi : 0<i) :
    arc s (i-1)=arc s (j-1) ↔ (run s i).dir=(run s j).dir := by
  have hj := h.order
  rw [ends,Nat.sub_add_cancel hi,Nat.sub_add_cancel (by omega : 1≤j)]
  unfold node
  rw [h.same,eq_self,and_true,behind s hi,behind s (by omega : 0<j),h.same]
  exact arrive _ _ _

theorem outgoing (h : Next s i j) :
    arc s i=arc s j ↔ (run s i).dir≠(run s j).dir := by
  have step_at (i : Nat) :
      (run s (i+1)).pos=move (run s i).pos (turn (readColor s i) (run s i).dir) := rfl
  rw [ends]
  unfold node
  rw [h.same,eq_self,true_and,step_at,step_at,h.same,flipped h]
  exact step_after _ _ _ _ (same_cell_same_axis s h.same)

theorem previous (h : Next s i j) (hi : 0<i) :
    Again s (i-1) (j-1) ↔ (run s i).dir=(run s j).dir := by
  have hj := h.order
  refine ⟨fun hh => (incoming h hi).mp hh.same,?_⟩
  intro he
  refine ⟨by omega,(incoming h hi).mpr he,?_⟩
  intro k hk hl hx
  have hh := (ends.mp hx).2
  rw [Nat.sub_add_cancel hi] at hh
  exact h.clear (k+1) (by omega) (by omega) hh

theorem following (h : Next s i j) :
    Again s i j ↔ (run s i).dir≠(run s j).dir :=
  ⟨fun hh => (outgoing h).mp hh.same,
    fun he => ⟨h.order,(outgoing h).mpr he,
      fun k hk hl hx => h.clear k hk hl (ends.mp hx).1⟩⟩

theorem exactly_one (h : Next s i j) (hi : 0<i) :
    (Again s (i-1) (j-1) ∧ arc s i≠arc s j) ∨
    (Again s i j ∧ arc s (i-1)≠arc s (j-1)) := by
  by_cases he : (run s i).dir=(run s j).dir
  · exact .inl ⟨(previous h hi).mpr he,fun hh => (outgoing h).mp hh he⟩
  exact .inr ⟨(following h).mpr he,fun hh => he ((incoming h hi).mp hh)⟩

end LangtonsAnt.SignTrace.Grid.Local.Edge
