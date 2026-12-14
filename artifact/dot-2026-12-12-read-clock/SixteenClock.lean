import SiteClock

/-!
# The read clock modulo sixteen

We count visits to the parity class of (0,0). Exactly one of four
successive observations belongs to this class. The signed four-step
correction is `phase`. The two other ingredients are compressed
sums of the ray and incoming-edge coefficients from the site clock.
The resulting weights are checked directly on each kind of turn,
so no infinite summation or regularization is involved.
-/
namespace LangtonsAnt.ReadClock
open BoardTrace

def phase (q : Point) (d : Direction) : Int :=
  if q.1 % 2 = 0 then
    if q.2 % 2 = 0 then 0 else if d.horizontal then -1 else -3
  else
    if q.2 % 2 = 0 then (if d.horizontal then -3 else -1) else -2

def lower (q : Point) (d : Direction) : Int :=
  match d with
  | .east  => if q.2 % 2 = 0 then (q.1+1)/2 else 0
  | .west  => if q.2 % 2 = 0 then q.1/2+1 else 0
  | .north => if q.1 % 2 = 0 then (q.2+1)/2 else 0
  | .south => if q.1 % 2 = 0 then q.2/2+1 else 0

def pose (q : Point) (d : Direction) : Int := phase q d + 8 * lower q d

def ink (q : Point) (a : Int) : Int :=
  (if q.1 % 2 = 0 ∧ q.2 % 2 = 0 then 4*a else 0) +
  (if q.2 % 2 = 0 then 8*((q.1+1)/2) else 0) +
  (if q.1 % 2 = 0 then 8*((q.2+1)/2) else 0)

def ticket (s : State) (q : Point) : Int := ink q (signAt s q)

set_option maxHeartbeats 3000000 in
theorem tick_sixteen (q : Point) (d : Direction) (b : Bool) :
    (1 + -pose (move q (turn b d)) (turn b d) - -pose q d -
      turnSign b * ink q (if d.horizontal then 1 else -1)) % 16 = 0 := by
  obtain ⟨x,y⟩ := q
  by_cases hx : x%2 = 0 <;> by_cases hy : y%2 = 0 <;>
    cases d <;> cases b <;>
    simp [pose,phase,lower,ink,move,turn,turnSign,Direction.horizontal,
      Direction.left,Direction.right,hx,hy] <;>
    (repeat' first | split | omega)

theorem time_sixteen (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Records (ticket s) s.board (run s n).board xs) :
    ((n : Int) + -pose (run s n).pos (run s n).dir - -pose s.pos s.dir -
      bill (ticket s) s.board (run s n).board xs) % 16 = 0 := by
  apply ledger s 16 (ticket s) (fun r => -pose r.pos r.dir)
    (fun k => k) (by rfl) _ n hd hc
  intro k
  have ht : (((k+1 : Nat) : Int) - k) = 1 := by omega
  rw [ht,run_succ]
  unfold ticket
  rw [sign_run]
  exact tick_sixteen _ (run s k).dir ((run s k).board (run s k).pos)

def reading (s t : State) (xs : List Point) : Int :=
  (pose t.pos t.dir - pose s.pos s.dir + bill (ticket s) s.board t.board xs) % 16

theorem recovered_sixteen (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) :
    (n : Int) % 16 = reading s (run s n) xs := by
  have := time_sixteen s n hd (records_of_covers hc)
  unfold reading
  omega

theorem window_sixteen (s : State) (T n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers (run s T).board (run s (T+n)).board xs) :
    (n : Int) % 16 = reading (run s T) (run s (T+n)) xs := by
  rw [run_add] at hc ⊢
  exact recovered_sixteen (run s T) n hd hc

end LangtonsAnt.ReadClock
