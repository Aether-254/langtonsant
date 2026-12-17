import CapstanPrice
import CapstanJoint

/-!
# A simultaneous two-sided price and the return rebate

The coefficient 320 per dirty column is four times the
80-entry shortage of the eleven-entry clock. On a short side
the seven-entry clock recovers 16 ticks per missing column.
The final phase is bounded only once in the joint charge.
-/
namespace LangtonsAnt.Foreland.Capstan
open Plimsoll
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

structure Pair : Prop where
  long : Rate 11 80
  short : Rate 7 28

def gain (s : State) (i : Nat) := (x s i-s.pos.1).toNat

theorem Pair.one (u : Pair) (m : i≤N) :
    44*gain s i + 16*(13-gain s i) ≤ 4*flux s s.pos.1 N + 320*((front s N).length+1) := by
  have v := u.long.frontier (s:=s) m
  have w := u.short.frontier (s:=s) m
  unfold gain;omega

theorem Pair.tariff (u : Pair) (l : i≤N) (m : j≤N) :
    44*(gain s i+gain (back s) j) +
      16*((13-gain s i)+(13-gain (back s) j)) + phase s ≤
    N + phase (run s N) + 2*(x s N-s.pos.1).natAbs + 640 + 320*price s N := by
  have e := u.one (s:=s) l
  have w := u.one (s:=back s) m
  have f := joint s N
  unfold price;omega

theorem debit {r l a c : Nat}
    (g : a≤max r l)
    (v : 44*(r+l)+16*((13-r)+(13-l))≤c+2*a+640) :
    42*(r+l)+2*(max r l-a)+2*(min r l-13)+14*(13-min r l)≤c+614 := by
  omega

theorem Pair.rebate (u : Pair) (l : i≤N) (m : j≤N)
    (h : (x s N-s.pos.1).natAbs≤max (gain s i) (gain (back s) j)) :
    let R := gain s i
    let L := gain (back s) j
    42*(R+L)+2*(max R L-(x s N-s.pos.1).natAbs)+2*(min R L-13)+14*(13-min R L)≤
      N+615+320*price s N := by
  have g := u.tariff (s:=s) l m
  have t : phase (run s N)≤1 := by unfold phase;split <;> omega
  have z := debit (c:=N+1+320*price s N) h (by omega)
  dsimp only
  omega

#print axioms Pair.one
#print axioms Pair.tariff
#print axioms debit
#print axioms Pair.rebate
end LangtonsAnt.Foreland.Capstan
