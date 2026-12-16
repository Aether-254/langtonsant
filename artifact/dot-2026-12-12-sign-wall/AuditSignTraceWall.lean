import SignTraceWall

namespace LangtonsAnt.SignTrace.Wall

example {s : State} {R : Board} {c : Bool} {X : List Point} {B : Rect} {T P : Nat}
    (hoff : Apart R plain X c) (hs : Repeats (signal R s) T P)
    (hp : 0<P) (hx : B.Covers X) (ht : B.Has (run s T).pos) :
    ∃ v, HighwayFrom s (T+(if P%4=0 then P/2 else P)*(B.width+P)*(B.height+P)) P v := by
  rw [←explicit (s:=s) (X:=X) ⟨hp,R,c,hoff,hs⟩ B]
  exact highway hoff hs hp hx ht

example {s : State} {T P : Nat} {X : List Point} {B : Rect}
    (h : Driven s X T P) (hx : B.Covers X) (ht : B.Has (run s T).pos) :
    P%2=0 ∧ ¬B.Has (run s (deadline B T P)).pos :=
  ⟨parity h,departed h hx ht (Nat.le_refl _)⟩

#print axioms late
#print axioms match_late
#print axioms rigid
#print axioms stride
#print axioms midpoint
#print axioms parity
#print axioms adds
#print axioms one
#print axioms pair
#print axioms travel
#print axioms near
#print axioms earliest
#print axioms balanced
#print axioms maximum
#print axioms clock
#print axioms compact_injective
#print axioms valid_card
#print axioms count
#print axioms cost_cases
#print axioms congestion
#print axioms grid_mem
#print axioms grid_length
#print axioms size
#print axioms control
#print axioms interval
#print axioms last_return
#print axioms departed
#print axioms aligned
#print axioms highway
#print axioms explicit
#print axioms inside
#print axioms center
#print axioms clock_time
#print axioms square_bound
#print axioms clear_reference

end LangtonsAnt.SignTrace.Wall
