import DavitStart

/-!
# The start of every 26-step span stays west at 11 and 15

All three possible detours are treated. At step seven
the point is not on the level immediately below the record.
-/
namespace LangtonsAnt.Pigment.Davit
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

structure Launch (s : State) : Prop where
  lamps : Wake.Lamps s
  pale : Wake.Pale s
  off : ¬Wake.Switch s
  turn : Wake.Remote s

theorem launch (z : Span f r t u o p) (l : u=t+26) :
    Launch (viewed f.toState t r o) := by
  obtain ⟨g,y⟩ := incoming z l
  obtain ⟨a,b⟩ := Wake.light z.first g
  exact ⟨a,b,y,Wake.detour a b y⟩

theorem former (a : Pin s (i+1) (x,y) .west) : (run s i).pos=(x+1,y) := by
  have h := move_into s i
  rw [a.face,a.atP] at h
  simp only [move,Prod.mk.injEq] at h
  apply Prod.ext <;> simp only <;> omega

theorem Launch.seven (a : Launch s) : weight (run s 7).pos= -3 := by
  rw [former (i:=7) a.lamps.retreat.1];rfl

theorem west (a : Pin s k q .west) (l : k≤i) :
    2*(run s i).pos.1≤2*q.1+(i:Int)-k := by
  have v := Wake.travel (run s k) (i-k)
  rw [←run_add,show k+(i-k)=i by omega,a.atP,a.face,show tax .west=1 by rfl] at v
  have h : tax (run s i).dir≤1 := by unfold tax;split <;> omega
  omega

theorem Launch.eleven (a : Launch s) : (run s 11).pos.1≤ -3 := by
  have h := west (i:=11) a.lamps.retreat.1 (by decide)
  simp only at h;omega

theorem Launch.fifteen (a : Launch s) : (run s 15).pos.1≤ -3 := by
  cases a.turn with
  | west b h _ =>
    have v := west (i:=15) b (by decide)
    omega
  | side b _ =>
    have v := west (i:=15) b (by decide)
    simp only at v;omega
  | deep b _ _ => rw [former (i:=15) b];decide

#print axioms launch
#print axioms former
#print axioms Launch.seven
#print axioms west
#print axioms Launch.eleven
#print axioms Launch.fifteen
end LangtonsAnt.Pigment.Davit
