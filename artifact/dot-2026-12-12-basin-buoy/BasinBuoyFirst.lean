import BasinBuoyTurn

/-!
# The entering end of a run has a third high visit

The missing contact needed for the argument is on the west at
the lower sign, and east at the upper sign. The junction just
after the low is then making its first visit. Its two neighbors
and the low draw the square supplied to the color lemma.
-/
namespace LangtonsAnt.Basin.Buoy
open Grid Cone Cape Pier

def EndFree (s : State) (q : Bool) (x y : Int) :=
  if q then ¬At s q (x+1) (y-1) else ¬At s q (x-1) (y+1)

variable {s : State} {q : Bool} {x y : Int} {i k : Nat}

theorem Lone.earliest {n : Nat} (a : Pier.Lone s q x y n)
    (w : Pier.Hit s q x y i false) :
    ∀ j, (run s j).pos=(run s i).pos → i≤j := by
  obtain ⟨_,hl,u⟩ := a
  have he : n=i := by
    have := hl i w.here
    apply Nat.le_antisymm this
    apply Nat.le_of_not_gt
    intro hh
    rcases u with v|⟨t,_,p,r⟩
    · have := v i w.here
      omega
    exact w.diff p (r _ hh w.here)
  subst n
  exact fun j hj => hl _ (hj.trans w.here)

theorem Turn.first (u : Turn s q x y i) (e : Tip s q x y) (h : EndFree s q x y) :
    ∀ j, (run s j).pos=(run s (i+1)).pos → i+1≤j := by
  cases q
  · obtain ⟨_,a,_⟩ := e.up.only_south e.low h
    exact Lone.earliest a u.up
  have he : At s true (x+1-1) (y-1+1) := by
    rw [show x+1-1=x by omega,show y-1+1=y by omega];exact e.low
  obtain ⟨_,a,_⟩ := e.east.only_west h he
  exact Lone.earliest a u.east

theorem Tip.three (e : Tip s q x y) (h : EndFree s q x y) :
    Thrice s q (x+1) (y+1) := by
  obtain ⟨i,hi⟩ := e.low
  have u := e.turn hi
  have := u.time
  obtain ⟨k,rfl⟩ : ∃ k,i=k+2 := ⟨i-2,by omega⟩
  have v := e.limits.2
  have c := u.corner
  rw [Nat.add_sub_cancel] at c
  apply thrice v.side v.clear c _ u.mid _ (u.first e h)
  · cases q
    · exact u.east.color
    exact u.up.color
  cases q
  · exact u.up.color
  exact u.east.color

end LangtonsAnt.Basin.Buoy
