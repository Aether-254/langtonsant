import YardTen

/-!
# Completing the missing positions between rhythm checkpoints

The four omitted positions are derived from the pre-read colors.
All other endpoints are reused from TACK's symbolic sweep.
-/
namespace LangtonsAnt.Pigment.Yard
open Inlet Tack
set_option maxHeartbeats 820000
variable {s : State} {p q : Point} {d : Direction} {j : Nat}

theorem incoming (x : (run s j).pos=p) (y : (run s (j+1)).pos=q)
    (h : move p d=q) : Pin s (j+1) q d := by
  refine ⟨y,?_⟩
  have a := move_into s j
  rw [x,y,←h] at a
  cases d <;> cases c : (run s (j+1)).dir <;> rw [c] at a <;>
    first | rfl | (simp only [move,Prod.mk.injEq] at a;omega)

structure Rails (s : State) : Prop where
  sweep : Sweep s
  p7 : Pin s 7 (-1,0) .south
  p9 : Pin s 9 (-2,-1) .south
  p10 : Pin s 10 (-1,-1) .east
  p11 : Pin s 11 (-1,0) .north

theorem rails (a : Sweep s) : Rails s := by
  have p0 := a.zero
  obtain ⟨p1,p2,p3,p4⟩ := a.turns
  have p5 : Pin s 5 (-2,1) .north := incoming p4.atP a.rhythm.at5 rfl
  have p6 : Pin s 6 (-1,1) .east := incoming p5.atP a.rhythm.at6 rfl
  have c6 : (run s 6).board (-1,1)=false :=
    p5.keep (p4.keep (p3.keep (p2.keep (p1.keep (p0.keep a.c6 (by decide)) (by decide))
      (by decide)) (by decide)) (by decide)) (by decide)
  have p7 : Pin s 7 (-1,0) .south := p6.next c6
  have p8 : Pin s 8 (-2,0) .west := incoming p7.atP a.rhythm.at8 rfl
  have c4 : (run s 4).board (-2,0)=false :=
    p3.keep (p2.keep (p1.keep (p0.keep a.c4 (by decide)) (by decide)) (by decide)) (by decide)
  have c8 : (run s 8).board (-2,0)=true :=
    p7.keep (p6.keep (p5.keep (p4.toggle c4) (by decide)) (by decide)) (by decide)
  have p9 : Pin s 9 (-2,-1) .south := p8.next c8
  have c9 : (run s 9).board (-2,-1)=true :=
    p8.keep (p7.keep (p6.keep (p5.keep (p4.keep (p3.keep (p2.keep (p1.keep (p0.keep a.c9
      (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide))
      (by decide)) (by decide)) (by decide)
  have p10 : Pin s 10 (-1,-1) .east := p9.next c9
  have c2 : (run s 2).board (-1,-1)=false := p1.keep (p0.keep a.c2 (by decide)) (by decide)
  have c10 : (run s 10).board (-1,-1)=true :=
    p9.keep (p8.keep (p7.keep (p6.keep (p5.keep (p4.keep (p3.keep (p2.toggle c2)
      (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
  exact ⟨a,p7,p9,p10,p10.next c10⟩

#print axioms incoming
#print axioms rails
end LangtonsAnt.Pigment.Yard
