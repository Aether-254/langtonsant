import BasinLeveeLoad

/-!
# The signed endpoint value of a junction

An eastward request is worth −2, a westward request +2.
No request is worth zero. A peak receiving a request can
have just four hits only if a second, outward request
leaves via its opposite junction, provided that junction
has both of its low contacts.
-/
namespace LangtonsAnt.Basin.Levee
open Grid Cone Cape Pier Jetty Buoy Weir

noncomputable def value (s : State) (q : Bool) (x y : Int) : Int := by
  classical
  exact if East s q x y then -2 else if Westward s q x y then 2 else 0

variable {s : State} {q : Bool} {x y : Int}

theorem range (s : State) (q : Bool) (x y : Int) :
    -2≤value s q x y ∧ value s q x y≤2 := by
  unfold value;split <;> first | omega | (split <;> omega)

theorem status (h : Station s q x y) :
    (value s q x y= -2 ∧ East s q x y) ∨
    (value s q x y=0 ∧ ¬Tie s q x y) ∨
    (value s q x y=2 ∧ Westward s q x y) := by
  unfold value
  rw [directed h]
  split
  · exact .inl ⟨rfl,by assumption⟩
  split
  · exact .inr (.inr ⟨rfl,by assumption⟩)
  exact .inr (.inl ⟨rfl,fun e => e.elim (by assumption) (by assumption)⟩)

theorem left_load (a : Tip s q x y) (l : At s q (x-1) (y+1)) :
    Load s q x y true := by
  obtain ⟨_,_,_,f⟩ := a.up.paired.mp ⟨a.low,l⟩
  exact f.right_pair a.limits.1

theorem right_load (a : Tip s q x y) (r : At s q (x+1) (y-1)) :
    Load s q x y false := by
  obtain ⟨_,_,_,g⟩ := a.east.paired.mp ⟨r,by
    rw [show x+1-1=x by omega,show y-1+1=y by omega]
    exact a.low⟩
  have v := g.north_pair a.limits.2
  rw [show y-1+2=y+1 by omega,show y-1+1=y by omega] at v
  exact v

theorem East.transfer (a : Tip s q x y) (d : East s q x y) (r : At s q (x+1) (y-1))
    (h : ¬Five s q x y) : East s q (x+1) (y-1) := by
  obtain ⟨_,_,_,_,v⟩ := d.claim a
  have p := tie_right a (v.pass a (right_load a r) h)
  exact ((directed a.limits.2).mp p).resolve_right (fun e => h (double a d e))

theorem Westward.transfer (a : Tip s q x y) (d : Westward s q (x+1) (y-1))
    (l : At s q (x-1) (y+1)) (h : ¬Five s q x y) : Westward s q x y := by
  obtain ⟨_,_,_,_,v⟩ := d.claim a
  have p := tie_left a (v.pass a (left_load a l) h)
  exact ((directed a.limits.1).mp p).resolve_left (fun e => h (double a e d))

theorem East.value_eq (d : East s q x y) : value s q x y= -2 := by
  unfold value
  rw [ite_eq_left d]

theorem Westward.value_eq (h : Station s q x y) (d : Westward s q x y) :
    value s q x y=2 := by
  have n := fun p => opposite h p d
  unfold value
  rw [ite_eq_right n,ite_eq_left d]

end LangtonsAnt.Basin.Levee
