import SiteClock
import AxialCurrent

/-!
# A mod-four formula for one port

The west or south port of p is read from one closed northeast
quadrant. On its near ray the weight is a signed checkerboard; in
the remaining quadrant it is two. Endpoint terms use the incoming
heading because the port convention counts turns rather than steps.
-/
namespace LangtonsAnt.ReadClock.Quadrant
open BoardTrace AxialCurrent

/-- false = west, true = south. -/
def side (b : Bool) : Direction := if b then .south else .west

abbrev NE (p q : Point) : Prop := p.1 ≤ q.1 ∧ p.2 ≤ q.2

def rayCost (b : Bool) (p q : Point) (k : Int) : Int :=
  if NE p q then if coord (!b) q = coord (!b) p then k else 2 else 0

def weightAt (b : Bool) (p : Point) (s : State) (q : Point) : Int :=
  rayCost b p q (signAt s q)

def offset (b : Bool) (p q : Point) (d : Direction) : Int :=
  if NE p q then
    if d = side b then if coord (!b) q = coord (!b) p then 1 else 0
    else if d = opp (side b) then
      if coord (!b) q = coord (!b) p ∧ coord b p < coord b q then -1 else 0
    else if d = side (!b) then 2
    else if coord (!b) p < coord (!b) q then 2 else 0
  else 0

def correction (b : Bool) (p : Point) (s : State) : Int := offset b p s.pos s.dir

def occur (b : Bool) (p q : Point) (d : Direction) (c : Bool) : Int :=
  (if q = p ∧ d = opp (side b) then 1 else 0) +
  (if q = p ∧ turn c d = side b then 1 else 0)

set_option maxHeartbeats 1400000 in
theorem charge (b : Bool) (p q : Point) (d : Direction) (c : Bool) :
    (occur b p q d c + offset b p (move q (turn c d)) (turn c d) -
      offset b p q d - turnSign c * rayCost b p q (if d.horizontal then 1 else -1)) % 4 = 0 := by
  cases b <;> cases d <;> cases c <;>
    simp [occur,offset,turn,side,opp,Direction.left,Direction.right,Direction.horizontal,
      rayCost,NE,coord,turnSign,move,Prod.ext_iff] <;>
    (repeat' first | split | omega)

theorem port_rule (b : Bool) (p : Point) (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Records (weightAt b p s) s.board (run s n).board xs) :
    ((port s p (side b) n : Int) + correction b p (run s n) - correction b p s -
      bill (weightAt b p s) s.board (run s n).board xs) % 4 = 0 := by
  apply ledger s 4 (weightAt b p s) (correction b p) (fun k => port s p (side b) k)
    (by rfl) _ n hd hc
  intro k
  have hi : ((port s p (side b) (k+1) : Nat) : Int) - port s p (side b) k =
      occur b p (run s k).pos (run s k).dir ((run s k).board (run s k).pos) := by
    have aux (P Q : Prop) [Decidable P] [Decidable Q] (k : Nat) :
        (((k + (if P then 1 else 0) + (if Q then 1 else 0)) : Nat) : Int) - k =
        (if P then 1 else 0) + (if Q then 1 else 0) := by
      by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq] <;> omega
    rw [port]
    exact aux ((run s k).pos = p ∧ (run s k).dir = opp (side b))
      ((run s k).pos = p ∧ (step (run s k)).dir = side b) _
  rw [hi,run_succ,weightAt,sign_run]
  exact charge b p (run s k).pos (run s k).dir ((run s k).board (run s k).pos)

end LangtonsAnt.ReadClock.Quadrant
