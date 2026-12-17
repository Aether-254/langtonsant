import TernLoop

/-!
# Two lower-loop colors delivered by a ten-update span

At the first span's indices 2 and 6 the same white site
is flipped twice, while its neighbor is flipped once. The
readout refers to the second record's frame.
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem initial (a : Four s) (b : Bight.Rear s.board) :
    (run s 10).board (-1,-1)=false ∧ (run s 10).board (0,-1)=true := by
  obtain ⟨p1,p2,p3,p4⟩ := a.turns
  have p0 := a.zero
  have w := Bight.circle p0.atP p0.face b a.c0
  have h := p3.keep (p2.keep (p1.keep (p0.keep b.2.2.2.1 (by decide)) (by decide))
    (by decide)) (by decide)
  have p5 : Pin s 5 (-2,-1) .south := p4.next h
  have j := p4.keep (p3.keep (p2.keep (p1.keep (p0.keep b.2.2.2.2 (by decide))
    (by decide)) (by decide)) (by decide)) (by decide)
  have p6 : Pin s 6 (-1,-1) .east := p5.next j
  have c := p1.keep (p0.keep a.c2 (by decide)) (by decide)
  have p7 : Pin s 7 (-1,0) .north :=
    p6.next (p5.keep (p4.keep (p3.keep (p2.toggle c) (by decide)) (by decide)) (by decide))
  have p8 : Pin s 8 (0,0) .east := ⟨w.at_origin,w.east⟩
  have p9 : Pin s 9 (0,1) .north := p8.next w.black
  have z := p6.toggle (p5.keep (p4.keep (p3.keep (p2.toggle c)
    (by decide)) (by decide)) (by decide))
  have d := p3.keep (p2.keep (p1.toggle (p0.keep a.c1 (by decide))) (by decide)) (by decide)
  have k := p6.keep (p5.keep (p4.keep d (by decide)) (by decide)) (by decide)
  exact ⟨p9.keep (p8.keep (p7.keep z (by decide)) (by decide)) (by decide),
    p9.keep (p8.keep (p7.keep k (by decide)) (by decide)) (by decide)⟩

theorem prior (z : Span f r t u o p) (l : u=t+10) :
    (viewed f.toState u r p).board (-2,-2)=false ∧
    (viewed f.toState u r p).board (-1,-2)=true := by
  have q : profile f.toState t r o 2=5 := by
    rcases Wake.roster z with ⟨b,_,_⟩|⟨_,_,b,_⟩|⟨_,_,b,_⟩|⟨_,b⟩ <;> omega
  have x := (exact_test z.first.site z.first.high).1.mp q
  have e := (z.first.site.trigger (by have b := z.first.high;omega)).mpr x
  have b : Bight.Rear (viewed f.toState t r o).board := by
    rw [viewed,normalize_run];exact e.receipt
  rw [l,(Yard.exact_ten z q).2,Tern.recenter (x:=(-1,-1)) _ _ _ _ rfl,
    Tern.recenter (x:=(0,-1)) _ _ _ _ rfl]
  exact initial z.first.first b


#print axioms initial
#print axioms prior
end LangtonsAnt.Pigment.Gaff
