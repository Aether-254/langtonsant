import TackStep

/-!
# Following the second sweep without inspecting unknown cells

Each color ci is transported from the initial receipt or the last
toggle at the same site. The only closed decisions below are
inequalities between named coordinates.
-/
namespace LangtonsAnt.Pigment.Tack
set_option maxHeartbeats 820000
variable {s : State}

structure Rhythm (s : State) : Prop where
  at5 : (run s 5).pos=(-2,1)
  at6 : (run s 6).pos=(-1,1)
  at8 : (run s 8).pos=(-2,0)
  at12 : (run s 12).pos=(-2,0)
  at13 : (run s 13).pos=(-2,1)
  at14 : (run s 14).pos=(-3,1)

theorem Sweep.rhythm (a : Sweep s) : Rhythm s := by
  have p0 := a.zero
  obtain ⟨p1,p2,p3,p4⟩ := a.turns
  have c2 : (run s 2).board (-1,-1)=false :=
    p1.keep (p0.keep a.c2
        (by decide)) (by decide)
  have c3 : (run s 3).board (-1,0)=true :=
    p2.keep (p1.keep (p0.keep a.c3 (by decide)) (by decide)) (by decide)
  have c4 : (run s 4).board (-2,0)=false :=
    p3.keep (p2.keep (p1.keep (p0.keep a.c4 (by decide)) (by decide)) (by decide)) (by decide)
  have p5 : Pin s 5 (-2,1) .north := p4.next c4
  have c5 : (run s 5).board (-2,1)=false :=
    p4.keep (p3.keep (p2.keep (p1.keep (p0.keep a.c5 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
  have p6 : Pin s 6 (-1,1) .east := p5.next c5
  have c6 : (run s 6).board (-1,1)=false :=
    p5.keep (p4.keep (p3.keep (p2.keep (p1.keep (p0.keep a.c6 (by decide)) (by decide)) (by decide)) (by decide))
        (by decide)) (by decide)
  have p7 : Pin s 7 (-1,0) .south := p6.next c6
  have c7 : (run s 7).board (-1,0)=false :=
    p6.keep (p5.keep (p4.keep (p3.toggle c3) (by decide)) (by decide)) (by decide)
  have p8 : Pin s 8 (-2,0) .west := p7.next c7
  have c8 : (run s 8).board (-2,0)=true :=
    p7.keep (p6.keep (p5.keep (p4.toggle c4) (by decide)) (by decide)) (by decide)
  have p9 : Pin s 9 (-2,-1) .south := p8.next c8
  have c9 : (run s 9).board (-2,-1)=true :=
    p8.keep (p7.keep (p6.keep (p5.keep (p4.keep (p3.keep (p2.keep (p1.keep (p0.keep a.c9 (by decide)) (by decide))
        (by decide))
        (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
  have p10 : Pin s 10 (-1,-1) .east := p9.next c9
  have c10 : (run s 10).board (-1,-1)=true :=
    p9.keep (p8.keep (p7.keep (p6.keep (p5.keep (p4.keep (p3.keep (p2.toggle c2) (by decide)) (by decide)) (by decide))
        (by decide))
        (by decide)) (by decide)) (by decide)
  have p11 : Pin s 11 (-1,0) .north := p10.next c10
  have c11 : (run s 11).board (-1,0)=true :=
    p10.keep (p9.keep (p8.keep (p7.toggle c7) (by decide)) (by decide)) (by decide)
  have p12 : Pin s 12 (-2,0) .west := p11.next c11
  have c12 : (run s 12).board (-2,0)=false :=
    p11.keep (p10.keep (p9.keep (p8.toggle c8) (by decide)) (by decide)) (by decide)
  have p13 : Pin s 13 (-2,1) .north := p12.next c12
  have c13 : (run s 13).board (-2,1)=true :=
    p12.keep (p11.keep (p10.keep (p9.keep (p8.keep (p7.keep (p6.keep (p5.toggle c5) (by decide)) (by decide))
        (by decide))
        (by decide)) (by decide)) (by decide)) (by decide)
  have p14 : Pin s 14 (-3,1) .west := p13.next c13
  exact ⟨p5.atP,p6.atP,p8.atP,p12.atP,p13.atP,p14.atP⟩

#print axioms Sweep.rhythm
end LangtonsAnt.Pigment.Tack
