import YardDelay

/-!
# Five Q₂ visits give the next eligible record exactly ten steps later

The first eight steps are BIGHT's unedited loop. The following
north and east moves are entirely above its old footprint.
-/
namespace LangtonsAnt.Pigment.Yard
open Inlet Tack Sluice Palette
open Buoy (place)
set_option maxHeartbeats 770000
variable {s : State} {f : FiniteState} {r : Direction} {o p : Point}
  {n t u : Nat}

theorem white (e : Arrival s t) (h : 0≤weight p) : (run s t).board p=false := by
  rw [board_unchanged_of_avoids]
  · exact e.clean _ (by omega)
  intro j v x
  have a := e.past j v
  rw [x] at a
  omega

theorem loop (a : Four s) (e : Bight.Rear s.board) (v : s.board (0,1)=false) :
    Delay s 10 ∧ (run s 9).pos=(0,1) ∧ (run s 10).pos=(1,1) := by
  have b := Bight.circle a.zero.atP a.zero.face e a.c0
  have c : Pin s 8 (0,0) .east := ⟨b.at_origin,b.east⟩
  have d : Pin s 9 (0,1) .north := c.next b.black
  have f : (run s 8).board (0,1)=false := (b.frozen (by decide) (by decide)).trans v
  have g : Pin s 10 (1,1) .east := d.next (c.keep f (by decide))
  exact ⟨(four a).walk c.atP (by decide),d.atP,g.atP⟩

theorem ten (a : High f t r o) (x : profile f.toState t r o 2=5) :
    Record f.toState (t+10) r (place r o (1,1)) := by
  have v := (exact_test a.site a.high).1.mp x
  have e := (a.site.trigger (by have b := a.high;omega)).mpr v
  have h := a.site.arrival (by have b := a.high;omega)
  have g : Bight.Rear (viewed f.toState t r o).board := by
    rw [viewed,normalize_run]
    exact e.receipt
  obtain ⟨d,p,q⟩ := loop a.first g (white h (by decide))
  exact finish (k:=9) a.site d p q rfl rfl

theorem exact_ten (a : Span f r t u o p) (x : profile f.toState t r o 2=5) :
    u=t+10 ∧ p=place r o (1,1) := by
  apply Tack.unique a.last (ten a.first x)
  rw [a.rise,Bight.shifted];rfl

#print axioms white
#print axioms loop
#print axioms ten
#print axioms exact_ten
end LangtonsAnt.Pigment.Yard
