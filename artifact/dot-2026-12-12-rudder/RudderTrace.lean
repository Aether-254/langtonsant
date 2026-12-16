import RudderBranch

/-!
# Contacts with the starting diagonal before the next pivot

Through index 7 or 15 of a short diagonal jump, only the origin
is on level zero. In a twenty-step vertical jump there is exactly
one more contact before the pivot, namely index 6.
-/
namespace LangtonsAnt.Pigment.Rudder
open Inlet Sluice Tack
open Wake (Below)
set_option maxHeartbeats 830000
variable {s : State} {i : Nat}

theorem six (a : Four s) : Below s 6 := by
  obtain ⟨x,y,_,z⟩ := a.turns
  have h : Below s 2 := (Wake.start s).walk x.atP (by decide)
  have v : Below s 4 := h.walk y.atP (by decide)
  exact v.walk z.atP (by decide)

theorem eight (a : Four s) (e : Bight.Rear s.board) : Below s 8 := by
  obtain ⟨p1,p2,p3,p4⟩ := a.turns
  have b : (run s 4).board (-2,0)=true :=
    p3.keep (p2.keep (p1.keep (a.zero.keep e.2.2.2.1 (by decide)) (by decide))
      (by decide)) (by decide)
  have p5 : Pin s 5 (-2,-1) .south := p4.next b
  have h : Below s 5 := fun j v w => six a j v (by omega)
  exact h.walk p5.atP (by decide)

theorem sixteen (a : Wake.Lamps s) (h : Wake.Switch s) : Below s 16 := by
  obtain ⟨p8,b,d⟩ := a.retreat
  have c8 : (run s 8).board (-4,0)=true := by rw [b];exact h.1
  have c9 : (run s 8).board (-4,-1)=true := by rw [b];exact h.2
  obtain ⟨c10,c11,c12,_⟩ := a.corners
  have p9 : Pin s 9 (-4,-1) .south := p8.next c8
  have p10 : Pin s 10 (-3,-1) .east := p9.next (p8.keep c9 (by decide))
  have p11 : Pin s 11 (-3,0) .north := p10.next (p9.keep (p8.keep c10 (by decide)) (by decide))
  have p12 : Pin s 12 (-2,0) .east :=
    p11.next (p10.keep (p9.keep (p8.keep c11 (by decide)) (by decide)) (by decide))
  have p13 : Pin s 13 (-2,-1) .south :=
    p12.next (p11.keep (p10.keep (p9.keep (p8.keep c12 (by decide)) (by decide))
      (by decide)) (by decide))
  have z : Below s 13 := d.walk p10.atP (by decide)
  exact z.walk p13.atP (by decide)

theorem twelve (a : Sweep s) (x : s.board (-3,1)=true) :
    Below (run s 6) 12 := by
  obtain ⟨h,b⟩ := Yard.corner a
  have y : (run s 14).board (-3,1)=true := by rw [b];exact x
  have p : Pin s 15 (-3,0) .south := h.next y
  have e := Yard.rails a
  have a1 : (run (run s 6) 1).pos=(-1,0) := by rw [←run_add];exact e.p7.atP
  have a2 : (run (run s 6) 2).pos=(-2,0) := by rw [←run_add];exact a.rhythm.at8
  have a4 : (run (run s 6) 4).pos=(-1,-1) := by rw [←run_add];exact e.p10.atP
  have a6 : (run (run s 6) 6).pos=(-2,0) := by rw [←run_add];exact a.rhythm.at12
  have a8 : (run (run s 6) 8).pos=(-3,1) := by rw [←run_add];exact a.rhythm.at14
  have a9 : (run (run s 6) 9).pos=(-3,0) := by rw [←run_add];exact p.atP
  have w2 : Below (run s 6) 2 := (Wake.start _).walk a1 (by decide)
  have w4 : Below (run s 6) 4 := w2.walk a2 (by decide)
  have w6 : Below (run s 6) 6 := w4.walk a4 (by decide)
  have w8 : Below (run s 6) 8 := w6.walk a6 (by decide)
  have w9 : Below (run s 6) 9 := w8.walk a8 (by decide)
  exact w9.walk a9 (by decide)

#print axioms six
#print axioms eight
#print axioms sixteen
#print axioms twelve
end LangtonsAnt.Pigment.Rudder
