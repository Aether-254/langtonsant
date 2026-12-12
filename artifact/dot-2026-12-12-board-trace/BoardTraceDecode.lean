import BoardTraceDistance

/-!
# Recovering the ant from a board snapshot

Given an initial state, a later board and a duplicate-free cover of the
changed cells, recover the later position and heading without knowing the
elapsed time or simulating the run. All sums are over explicit finite
sets; the two boards need not have finite support.
-/
namespace LangtonsAnt.BoardTrace

/-- Reconstruct a single clipped coordinate from its residue. -/
def readStripe (b : Bool) (X : Int) (s : State) (c : Board) (xs : List Point) : Int :=
  fold4 (ray b X s - stripe b X s.board c xs)

theorem readStripe_run (b : Bool) (X : Int) (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) :
    readStripe b X s (run s n).board xs = clip (coord b (middle (run s n))) X := by
  have := stripe_run b X s n hd hc
  rw [← ray_fold]
  unfold readStripe fold4
  omega

/-- Sum the integer stripes in [L,L+d). -/
def scan (f : Int → Int) (L : Int) : Nat → Int
  | 0 => 0
  | d+1 => scan f L d + f (L+d)

theorem scan_clip (f : Int → Int) (m L : Int) (d : Nat)
    (hf : ∀ X, f X = clip m X) :
    scan f L d = remainder m L - remainder m (L+d) := by
  induction d with
  | zero => simp [scan]
  | succ d ih =>
    rw [scan,ih,hf]
    unfold clip
    rw [show L + ↑(d+1) = L+d+1 by omega]
    omega

/-- The midpoint bound supplies a finite search interval. -/
def readAxis (b : Bool) (s : State) (c : Board) (xs : List Point) : Int :=
  let R := xs.length + 1
  let L := (coord b (middle s))/2 - R
  scan (fun X => readStripe b X s c xs) L (2*R) - 1 + 2*L

theorem readAxis_run (b : Bool) (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) :
    readAxis b s (run s n).board xs = coord b (middle (run s n)) := by
  have hm := midpoint_distance b s n hd hc
  dsimp only [readAxis]
  rw [scan_clip _ _ _ _ (fun X => readStripe_run b X s n hd hc)]
  unfold remainder
  omega

/-- The axis sector singles out one of the two endpoints of the edge. -/
def orient (a : Int) (p : Point) : Point × Direction :=
  if p.1 % 2 = 0 then
    if (p.1/2 + (p.2+1)/2) % 2 = a then
      ((p.1/2,(p.2+1)/2),.north)
    else ((p.1/2,(p.2-1)/2),.south)
  else
    if ((p.1+1)/2 + p.2/2 + 1) % 2 = a then
      (((p.1+1)/2,p.2/2),.east)
    else (((p.1-1)/2,p.2/2),.west)

theorem orient_middle (s : State) : orient (axisParity s) (middle s) = (s.pos,s.dir) := by
  cases hd : s.dir <;>
    simp [orient,axisParity,weight,middle,hd,move,Direction.horizontal] <;>
    omega

def readHead (s : State) (c : Board) (xs : List Point) : Point × Direction :=
  orient (axisParity s) (readAxis false s c xs,readAxis true s c xs)

/-- Constructive head decoder. An elapsed time appears only in the
correctness statement, never as an input to the decoder. -/
theorem readHead_run (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) :
    readHead s (run s n).board xs = ((run s n).pos,(run s n).dir) := by
  unfold readHead
  rw [readAxis_run false s n hd hc,readAxis_run true s n hd hc,← axisParity_run s n]
  exact orient_middle _

theorem readHead_window (s : State) (m n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers (run s m).board (run s (m+n)).board xs) :
    readHead (run s m) (run s (m+n)).board xs =
      ((run s (m+n)).pos,(run s (m+n)).dir) := by
  rw [run_add] at hc ⊢
  exact readHead_run _ _ hd hc

end LangtonsAnt.BoardTrace

