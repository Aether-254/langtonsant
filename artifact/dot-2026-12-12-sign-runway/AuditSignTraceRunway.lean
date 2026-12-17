import SignTraceRunway

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway

example {s z : State} {T U L n : Nat} (hc : need n≤L) :
    (∀ a k, 0<k → 4*k+1≤n → a+(4*k+2)≤L → reel s (T+a) k=reel z (U+a) k) ↔
    (∀ a d, a+d<L → d<n → (Hit s (T+a) d ↔ Hit z (U+a) d)) :=
  finite_iff hc

example {s z : State} {T U k : Nat} (hk : 2≤k) :
    Even s z T U (8*k+3) (4*k+1) ↔ Rows s z T U (8*k+3) (4*k+1) := by
  have hc := Nat.le_of_eq (linear hk)
  exact ⟨recover hc,observe⟩

example {s z : State} {T U L i j : Nat} (h : Even s z T U (max L (need L)) L)
    (hi : i<L) (hj : j<L) :
    (run s (T+i)).pos=(run s (T+j)).pos ↔
    (run z (U+i)).pos=(run z (U+j)).pos :=
  full_box h hi hj

#print axioms Double.head
#print axioms Double.diverge
#print axioms Double.rejoin
#print axioms four
#print axioms move_step
#print axioms unit
#print axioms turns
#print axioms along
#print axioms weight_proj
#print axioms separate
#print axioms UnitStep.changes
#print axioms UnitStep.parallel
#print axioms Five.recover
#print axioms UnitStep.line
#print axioms advance
#print axioms line
#print axioms impossible
#print axioms permitted
#print axioms Opposes.symm
#print axioms Opposes.other
#print axioms Opposes.turn
#print axioms Opposes.move
#print axioms Opposes.no_pair
#print axioms Opposes.no_initial
#print axioms compatible
#print axioms nearby
#print axioms Even.trim
#print axioms seed
#print axioms plain
#print axioms relay
#print axioms critical
#print axioms short
#print axioms length
#print axioms linear
#print axioms cap
#print axioms recover
#print axioms observe
#print axioms finite_iff
#print axioms finite_bits
#print axioms full_box

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway
