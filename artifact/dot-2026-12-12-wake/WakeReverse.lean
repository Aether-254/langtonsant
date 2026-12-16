import YardTwenty

/-!
# Reversing the last visit when the center count is two

Both Q₂ visits must leave east: they supply the two east arrivals
to the pivot. In particular, there is no west arrival from Q₂ to
the next lower position. No claim here about arbitrary later visits.
-/
namespace LangtonsAnt.Pigment.Wake
open Inlet Sluice Palette
set_option maxHeartbeats 815000
variable {s : State} {m n j k : Nat}

theorem separate (e : Fresh s n) (v : histogram s n 2=2)
    (x : (run s j).pos=Q 2) (y : (run s k).pos=Q 2)
    (l : j<k) (u : k<n) : False := by
  have a := Tack.increase x l
  have b := Tack.increase y u
  have p : (run s n).pos=Q 2 := e.back_three.1
  have c := Tack.increase (j:=n+3) p (by omega)
  unfold histogram at v
  omega

theorem east (e : Fresh s n) (v : histogram s n 2=2)
    (x : (run s j).pos=Q 2) (h : j<n) : (run s (j+1)).dir=.east := by
  obtain ⟨i,b,p⟩ := e.entry_credit
  cases i with
  | zero =>
    have u := e.low
    rw [run_zero] at p
    rw [p,show weight (-1,-1)= -2 by rfl] at u
    omega
  | succ i =>
    obtain ⟨q,d⟩ := (after (i:=2) e.toArrival (j:=i) (by omega)).mp p
    have l : i<n := by omega
    have a : i=j := by
      rcases Nat.lt_trichotomy i j with w|w|w
      · exact False.elim (separate e v q x w h)
      · exact w
      exact False.elim (separate e v x q w l)
    rwa [←a]

theorem room (e : Fresh s n) (v : histogram s n 2=2) : 4≤n := by
  obtain ⟨i,b,p⟩ := e.entry_credit
  obtain ⟨j,w,y⟩ := e.two.mp v
  have a := rising s i
  have u := e.low
  rw [p,show weight (-1,-1)= -2 by rfl] at a
  have x : i≠n := by
    intro h;rw [h,e.back_three.1] at p;contradiction
  have z : i≠j := by
    intro h;rw [h,y] at p;contradiction
  omega

structure Last (s : State) (m : Nat) : Prop where
  base : (run s (m+1)).pos=(-3,-1)
  face : (run s (m+1)).dir=.east
  low : (run s (m+2)).pos=(-3,0)
  north : (run s (m+2)).dir=.north
  top : (run s (m+3)).pos=(-2,0)
  high : (run s (m+3)).dir=.east

theorem last (e : Fresh s (m+4)) (v : histogram s (m+4) 2=2) : Last s m := by
  obtain ⟨j,w,y⟩ := e.two.mp v
  rw [show j=m+3 by omega] at y
  obtain ⟨q,d⟩ := (after (i:=3) e.toArrival (j:=m+2) (by omega)).mp y
  have z : (run s (m+2)).dir=.north := by
    rcases low_axis e.toArrival q with h|h
    · exact h
    have k := (before (i:=3) e.toArrival (k:=m+1) (by omega)).mpr ⟨q,h⟩
    exact False.elim (e.early (by omega) k y)
  have x : (run s (m+1)).pos=(-3,-1) := by
    have u := move_into s (m+1)
    rw [z,q] at u
    simp only [move,Q,Prod.mk.injEq] at u
    apply Prod.ext <;> simp only <;> omega
  refine ⟨x,?_,q,z,y,d⟩
  have p := e.parity (m+1)
  rw [axisParity,x,show weight (-3,-1)= -4 by rfl] at p
  cases h : (run s (m+1)).dir <;> rw [h] at p <;> first | rfl | contradiction | skip
  have g : (run s m).pos=Q 2 := by
    have u := move_into s m
    rw [h,x] at u
    simp only [move,Prod.mk.injEq] at u
    apply Prod.ext <;> simp only [Q] <;> omega
  have u := east e v g (by omega)
  exact h.symm.trans u

#print axioms separate
#print axioms east
#print axioms room
#print axioms last
end LangtonsAnt.Pigment.Wake
