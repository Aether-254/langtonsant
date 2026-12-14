import PoseLap

/-!
# Directed-edge and axial-cut traffic from endpoint snapshots

Charge the arrivals at times 1 through n, not the poses at 0 through
n−1. Thus the initial virtual edge is not billed and the final actual
edge is billed. Arbitrary prices on directed edges work modulo four;
arbitrary prices per parallel cut work modulo eight.
-/
namespace LangtonsAnt.ReadClock
open BoardTrace

/-- The price of a real step is indexed by its target and heading. -/
def traffic (J : Toll) (s : State) : Nat → Int
  | 0 => 0
  | n+1 => traffic J s n + J (run s (n+1)).pos (run s (n+1)).dir

theorem traffic_eq (J : Toll) (s : State) (n : Nat) :
    traffic J s n = poseTotal J s n + J (run s n).pos (run s n).dir - J s.pos s.dir := by
  induction n with
  | zero => simp [traffic,poseTotal]
  | succ n ih =>
    rw [traffic,poseTotal,ih]
    omega

def readTraffic (m : Int) (J : Toll) (s : State) (c : Board) (xs : List Point) : Int :=
  let t := frame s c xs
  (readPoseCost m J s c xs + J t.pos t.dir - J s.pos s.dir) % m

theorem traffic_run {m : Int} {J : Toll} (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs)
    (h : LapRule m (axisParity s) J) :
    readTraffic m J s (run s n).board xs = traffic J s n % m := by
  unfold readTraffic
  rw [frame_run s n hd hc,readPoseCost_run s n hd hc ((lap_test _ _ _).mp h),traffic_eq]
  have hh := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod (poseTotal J s n) m)
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  exact carry (Int.dvd_of_emod_eq_zero hh) (by omega)

theorem any_traffic (J : Toll) (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) :
    readTraffic 4 J s (run s n).board xs = traffic J s n % 4 :=
  traffic_run s n hd hc (every_pose_four _ _)

def directed (p : Point) (e : Direction) (q : Point) (d : Direction) : Int :=
  if q=p ∧ d=e then 1 else 0

theorem directed_run (p : Point) (e : Direction) (s : State) (n : Nat)
    {xs : List Point} (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) :
    readTraffic 4 (directed p e) s (run s n).board xs = traffic (directed p e) s n % 4 :=
  any_traffic _ s n hd hc

/-- false selects vertical cuts; true horizontal cuts. Cut i separates
coordinate i−1 from coordinate i, charging either direction. -/
def prices (b : Bool) (f : Int → Int) (q : Point) : Direction → Int
  | .east  => if b then 0 else f q.1
  | .west  => if b then 0 else f (q.1+1)
  | .north => if b then f q.2 else 0
  | .south => if b then f (q.2+1) else 0

theorem price_lap (a : Int) (b : Bool) (f : Int → Int) (x y : Int) :
    lap a (prices b f) x y = 2 * f (coord b (x,y) + 1) := by
  unfold lap
  cases b <;> split <;> simp [prices,coord] <;> omega

theorem price_rule (a : Int) (b : Bool) (f : Int → Int) : LapRule 8 a (prices b f) := by
  intro x y
  rw [price_lap]
  exact ⟨f (coord b (x,y) + 1),by omega⟩

theorem priced_run (b : Bool) (f : Int → Int) (s : State) (n : Nat)
    {xs : List Point} (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) :
    readTraffic 8 (prices b f) s (run s n).board xs = traffic (prices b f) s n % 8 :=
  traffic_run s n hd hc (price_rule _ _ _)

theorem sharp_cut (a : Int) (b : Bool) (i : Int) :
    (∃ W P, PoseLaw 8 a (prices b (delta i)) W P) ∧
    ∀ m W P, PoseLaw m a (prices b (delta i)) W P → m ∣ 8 := by
  refine ⟨(pose_iff _ _ _).mpr (price_rule _ _ _),?_⟩
  intro m W P h
  have hh := (pose_iff m a _).mp ⟨W,P,h⟩ (i-1) (i-1)
  rw [price_lap] at hh
  cases b <;> simpa [coord,delta] using hh

end LangtonsAnt.ReadClock
