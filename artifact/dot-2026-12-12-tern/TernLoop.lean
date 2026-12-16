import TernOutside

/-!
# Exactly which old-loop bits the new record inherits

At the first east record with q₂=5, both western cells are
black. Each is read exactly once during the ten-step jump.
Recenter the white outputs using the actual displacement (1,1).
-/
namespace LangtonsAnt.Pigment.Tern
open Inlet Sluice Tack
open Buoy (place)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r : Direction} {o p x y : Point}
  {t u : Nat}

theorem washed (a : Four s) (b : Bight.Rear s.board) :
    (run s 10).board (-2,0)=false ∧ (run s 10).board (-2,-1)=false := by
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
  rw [Yard.paint p9.atP,Yard.paint p8.atP,Yard.paint p7.atP,Yard.paint p6.atP,
    Yard.paint p5.atP,Yard.paint p4.atP]
  exact ⟨by change (!(run s 4).board (-2,0))=false;rw [h];rfl,
    by change (!(run s 4).board (-2,-1))=false
       have z := p3.keep (p2.keep (p1.keep (p0.keep b.2.2.2.2 (by decide))
         (by decide)) (by decide)) (by decide)
       rw [z];rfl⟩

theorem recenter (s : State) (t : Nat) (r : Direction) (o : Point)
    (h : x=addPoint (1,1) y) :
    (viewed s (t+10) r (place r o (1,1))).board y=(run (viewed s t r o) 10).board x := by
  rw [viewed,viewed,←run_add,normalize_run,normalize_run]
  rw [←Bight.view,Bight.view_bit,←Bight.view,Bight.view_bit,chain r o h]

theorem handoff (z : Span f r t u o p) (l : u=t+10) :
    (viewed f.toState u r p).board (-3,-1)=false ∧
    (viewed f.toState u r p).board (-3,-2)=false := by
  have q : profile f.toState t r o 2=5 := by
    rcases Wake.roster z with ⟨b,_,_⟩|⟨_,_,b,_⟩|⟨_,_,b,_⟩|⟨_,b⟩ <;> omega
  have x := (exact_test z.first.site z.first.high).1.mp q
  have e := (z.first.site.trigger (by have b := z.first.high;omega)).mpr x
  have b : Bight.Rear (viewed f.toState t r o).board := by
    rw [viewed,normalize_run];exact e.receipt
  rw [l,(Yard.exact_ten z q).2,recenter (x:=(-2,0)) _ _ _ _ rfl,
    recenter (x:=(-2,-1)) _ _ _ _ rfl]
  exact washed z.first.first b

#print axioms washed
#print axioms recenter
#print axioms handoff
end LangtonsAnt.Pigment.Tern
