import SignTraceSlice
import SignEdgePair

/-!
# Two separated consecutive-visit events cannot align

Two adjacent directed arcs cannot both have their next traversal
at the same positive offset. Combined with the uniquely determined
two-step midpoint this excludes consecutive site returns at starts
separated by two moves with the same return lag.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo

open Bilateral Bilateral.Active Profiles Edge

variable {s z : State} {T U L W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

def corner (p q : Point) (b : Bool) : Point :=
  if b then (p.1,q.2) else (q.1,p.2)

theorem square (p : Point) (e : Direction) (b c : Bool) :
    move p (turn b e) = corner p
      (move (move p (turn b e)) (turn c (turn b e))) e.horizontal := by
  cases e <;> cases b <;> cases c <;> rfl

theorem middle (s : State) (i : Nat) :
    node s (i+1)=corner (node s i) (node s (i+2)) (run s i).dir.horizontal :=
  square _ _ (readColor s i) (readColor s (i+1))

theorem forced (hi : node s i=node s j) (hk : node s (i+2)=node s (j+2)) :
    node s (i+1)=node s (j+1) := by
  rw [middle s i,middle s j,hi,hk,same_cell_same_axis s hi]

theorem no_adjacent (h : Again s i j) (g : Again s (i+1) (j+1)) : False := by
  let R := fun k => i+1<k ∧ node s k=node s (i+1)
  have ht : R (j+1) := ⟨g.order,(Edge.ends.mp g.same).1.symm⟩
  obtain ⟨k,⟨hi,hq⟩,hm⟩ := exists_first_nat R ⟨_,ht⟩
  have hk : k≤j+1 := Nat.le_of_not_gt (fun hu => hm _ hu ht)
  have hn : Next s (i+1) k :=
    ⟨hi,hq.symm,fun a ha hb hh => hm _ hb ⟨ha,hh⟩⟩
  rcases exactly_one hn (by omega) with ⟨ha,hb⟩|⟨ha,hb⟩
  · by_cases he : k=j+1
    · exact hb (by rw [he];exact g.same)
    exact h.clear (k-1) (by omega) (by omega) ha.same.symm
  by_cases he : k=j+1
  · exact hb (by rw [he];exact h.same)
  exact g.clear k hi (by omega) ha.same.symm

theorem no_two (h : Next s i j) (g : Next s (i+2) (j+2)) : False := by
  have hx := forced (s:=s) (i:=i) (j:=j) h.same g.same
  have ho := h.order
  apply no_adjacent (s:=s) (i:=i) (j:=j)
  · exact ⟨ho,Edge.ends.mpr ⟨h.same,hx⟩,fun k hi hj hh => h.clear k hi hj (Edge.ends.mp hh).1⟩
  exact ⟨by omega,Edge.ends.mpr ⟨hx,g.same⟩,
    fun k hi hj hh => g.clear (k+1) (by omega) (by omega) (Edge.ends.mp hh).2⟩

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo
