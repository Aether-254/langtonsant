import QuarterTick
import ReadTimes

/-!
# Four port residues and an improved lower-time decoder

Use the quadrant bill directly for south and west ports. East and
north are read at the other ends of their edges, with the initial
and final incoming-port corrections required by the turn convention.
-/
namespace LangtonsAnt.ReadClock.Quadrant
open BoardTrace AxialCurrent DiagonalStrip

def near (b : Bool) (p : Point) (s t : State) (xs : List Point) : Nat :=
  ((bill (weightAt b p s) s.board t.board xs + correction b p s - correction b p t) % 4).toNat

def far (b : Bool) (p : Point) (s t : State) (xs : List Point) : Nat :=
  let d := opp (side b)
  let q := move p d
  (((near b q s t xs : Int) + incoming q (side b) t + incoming p d s -
    incoming p d t - incoming q (side b) s) % 4).toNat

def readPort (p : Point) (s t : State) (xs : List Point) : Direction → Nat
  | .west  => near false p s t xs
  | .east  => far false p s t xs
  | .south => near true p s t xs
  | .north => far true p s t xs

theorem near_run (b : Bool) (p : Point) (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) :
    near b p s (run s n) xs = port s p (side b) n % 4 := by
  have h := port_rule b p s n hd (records_of_covers hc)
  unfold near
  omega

theorem far_run (b : Bool) (p : Point) (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) :
    far b p s (run s n) xs = port s p (opp (side b)) n % 4 := by
  have hb := port_balance s p (opp (side b)) n
  rw [show opp (opp (side b)) = side b by cases b <;> rfl] at hb
  unfold far
  dsimp only
  rw [near_run _ _ s n hd hc]
  omega

theorem port_run (d : Direction) (p : Point) (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) :
    readPort p s (frame s (run s n).board xs) xs d = port s p d n % 4 := by
  rw [frame_run s n hd hc]
  cases d with
  | west => exact near_run false p s n hd hc
  | east => exact far_run false p s n hd hc
  | south => exact near_run true p s n hd hc
  | north => exact far_run true p s n hd hc

def paired (r : Direction → Nat) : Nat :=
  max (r .west + r .east) (r .south + r .north)

theorem paired_bounds (p : Point) (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) :
    let k := paired (readPort p s (frame s (run s n).board xs) xs)
    k ≤ (visitTimes s p n).length ∧
    k % 4 = (visitTimes s p n).length % 4 ∧
    localReading s (run s n).board xs p ≤ k := by
  dsimp only [paired]
  rw [port_run .west _ s n hd hc,port_run .east _ s n hd hc,
    port_run .south _ s n hd hc,port_run .north _ s n hd hc,local_read_run s n hd hc]
  have := port_axes s p n
  omega


/-!
# Integer turn tables

At each observed point the four port counts and the signed bit
difference uniquely determine the number of turns through each
specified pair of adjacent ports. This identity is exact, as opposed
to the four residues recovered without observing the trajectory.
-/

def hdg (i : Bool) : Direction := if i then .east else .west
def vdg (j : Bool) : Direction := if j then .north else .south
def leg (p : Point) (d : Direction) (s : State) : Nat :=
  incoming p d s + outgoing p d s

def corners (s : State) (p : Point) (i j : Bool) : Nat → Nat
  | 0 => 0
  | n+1 => corners s p i j n + leg p (hdg i) (run s n) * leg p (vdg j) (run s n)

def tint (s : State) (p : Point) (i j : Bool) : Int :=
  if i = j then signAt s p else -signAt s p

theorem turn_table_step (s : State) (p : Point) (i j : Bool) (n : Nat) :
    let r := run s n
    let x := leg p (hdg i) r
    let y := leg p (vdg j) r
    4*((x*y : Nat) : Int) + (if r.pos=p then 1 else 0 : Int) =
      2*(x : Int) + 2*(y : Int) +
      tint s p i j * (change s.board (step r).board p - change s.board r.board p) := by
  dsimp only
  by_cases hq : (run s n).pos = p
  · have hu := sign_run s n
    rw [hq] at hu
    have hc : change s.board (step (run s n)).board p - change s.board (run s n).board p =
        turnSign ((run s n).board p) := by
      cases hc : (run s n).board p <;> simp [change,step,flip,hq,hc,turnSign] <;> omega
    rw [hc,tint,hu]
    cases i <;> cases j <;> cases hd : (run s n).dir <;> cases hb : (run s n).board p <;>
      simp [leg,hdg,vdg,incoming,outgoing,hq,step,hd,hb,turn,Direction.horizontal,
        Direction.left,Direction.right,turnSign,opp]
  · have he : (step (run s n)).board p = (run s n).board p := flip_other _ (Ne.symm hq)
    simp [change,he,leg,incoming,outgoing,hq]

theorem turn_table (s : State) (p : Point) (i j : Bool) (n : Nat) :
    4*(corners s p i j n : Int) + (visitTimes s p n).length =
      2*(port s p (hdg i) n : Int) + 2*(port s p (vdg j) n : Int) +
      tint s p i j * change s.board (run s n).board p := by
  induction n with
  | zero =>
    have he : change s.board s.board p = 0 := by unfold change;omega
    simp [corners,visitTimes,port,he]
  | succ n ih =>
    have hp : ((visitTimes s p (n+1)).length : Int) =
        (visitTimes s p n).length + (if (run s n).pos=p then 1 else 0 : Int) := by
      by_cases he : (run s n).pos = p <;> simp [visitTimes,List.range_succ,he]
    have hx (d : Direction) : port s p d (n+1) = port s p d n + leg p d (run s n) := by
      rw [port,leg,Nat.add_assoc]
    have hh := turn_table_step s p i j n
    dsimp only at hh
    rw [Int.mul_sub] at hh
    rw [corners,hp,hx,hx,run_succ,Int.natCast_add,Int.natCast_add,Int.natCast_add]
    omega

theorem empty_pair (s : State) (p : Point) (i j : Bool) (n : Nat)
    (hd : port s p (hdg i) n = 0) (hv : port s p (vdg j) n = 0) :
    (visitTimes s p n).length ≤ 1 := by
  have h := turn_table s p i j n
  have hc : tint s p i j * change s.board (run s n).board p ≤ 1 := by
    unfold tint signAt change
    (repeat' first | split | omega)
  omega

theorem unique_corner (s : State) (p : Point) (n : Nat)
    (hp : (visitTimes s p n).length = 4)
    (hc : s.board p = (run s n).board p)
    (hr : ∀ d, port s p d n % 4 = 2) :
    ∀ i j, corners s p i j n = 1 := by
  have ha := port_axes s p n
  have ht (d : Direction) : port s p d n = 2 := by
    have := hr .north
    have := hr .east
    have := hr .south
    have := hr .west
    cases d <;> omega
  intro i j
  have h := turn_table s p i j n
  rw [ht,ht,show change s.board (run s n).board p = 0 by simp [change,hc],Int.mul_zero] at h
  omega

end LangtonsAnt.ReadClock.Quadrant
