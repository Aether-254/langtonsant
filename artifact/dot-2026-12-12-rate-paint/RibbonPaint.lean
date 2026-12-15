import RibbonEight

/-!
# Simultaneous traversal under a fixed chart

Each bit of a batch mask selects a possible initial view. Columns
and rows are stored twice on their overlap. Incoming horizontal and
vertical directions have codes 0 (u decreases), 2 (u increases),
3 (v decreases), 1 (v increases). In the positive chart a right
turn adds one modulo four. In the negative chart it subtracts one.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
namespace Paint

structure Batch where
  W : Nat
  H : Nat
  a : Bool
  pos : Bool
  cols : Nat
  rows : Nat

def atCell (u v : Nat) := Nat.add (Nat.mul 32 u) v

def hidden (b : Batch) (u v : Nat) :=
  Nat.ble b.W u && Nat.ble b.H v

def column (b : Batch) (u v : Nat) : Nat :=
  bif Nat.ble b.W u then Nat.shiftRight b.rows (atCell v u)
  else Nat.shiftRight b.cols (atCell u v)

/-- Per-bit black states among the selected lanes. -/
def dark (b : Batch) (x m u v : Nat) : Nat :=
  let e := Nat.land m (column b u v)
  bif Nat.beq (Nat.land 1 (Nat.shiftRight x (atCell u v))) 0 then e
  else Nat.xor m e

def select (b : Batch) (x m u v : Nat) (c : Bool) : Nat :=
  bif hidden b u v then m
  else bif c then dark b x m u v else Nat.xor m (dark b x m u v)

def rotate (pos c : Bool) (d : Nat) : Nat :=
  Nat.mod (Nat.add d (bif pos ^^ c then 1 else 3)) 4

def flipAt (x u v : Nat) : Nat := Nat.xor x (Nat.shiftLeft 1 (atCell u v))

/-- Remaining budget, position, heading, changes to both views, live lanes. -/
abbrev Visit := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool

/-- Only the depth, two change masks and live lanes remain at an exit. -/
abbrev Finish := Nat → Nat → Nat → Nat → Bool

def takeStep (next : Visit) (out : Finish) (r u v d x y m : Nat) : Bool :=
  bif Nat.beq m 0 then true
  else
    let X := flipAt x u v
    let Y := flipAt y v u
    let k := Nat.sub r 1
    bif Nat.beq d 0 then Nat.beq u 0 || next k (Nat.sub u 1) v 0 X Y m
    else bif Nat.beq d 2 then next k (Nat.add u 1) v 2 X Y m
    else bif Nat.beq d 1 then next k u (Nat.add v 1) 1 X Y m
    else bif Nat.beq v 0 then out u X Y m
    else next k u (Nat.sub v 1) 3 X Y m

def every : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && every n f

def byTwo (lo hi : Nat) (f : Nat → Bool) :=
  every (Nat.div (Nat.sub (Nat.add hi 2) lo) 2) (fun q => f (Nat.add lo (Nat.mul 2 q)))

def dist (u v : Nat) := Nat.add (Nat.sub u v) (Nat.sub v u)

/-- Crossing u=W−1 from the hidden corner. The renewed budget is
the earliest allowed crossing, so any later feasible crossing fits. -/
def backX (b : Batch) (next : Visit) (A B u v x y m : Nat) : Bool :=
  let dx := Nat.sub (Nat.add u 1) b.W
  !(Nat.ble dx A) ||
    byTwo (Nat.add b.H (bif b.a then 1 else 0))
      (min (Nat.sub A dx) (Nat.div (Nat.add (Nat.sub B 1) v) 2)) fun q =>
      let k := min (Nat.sub A dx) (Nat.sub (Nat.sub B 1) (dist v q))
      next (Nat.add (Nat.mul 2 k) 1) (Nat.sub b.W 1) q 0 x y m

/-- Crossing v=H−1. For H=0 this crosses directly into the exit plane. -/
def backY (b : Batch) (next : Visit) (out : Finish) (A B u v x y m : Nat) : Bool :=
  byTwo (Nat.add b.W (bif b.a then 0 else 1)) (Nat.sub (Nat.add u A) b.H) fun q =>
    !(Nat.ble (Nat.add u b.H) (Nat.add q A)) ||
      bif Nat.beq b.H 0 then out q x y m
      else
        let k := min (Nat.sub A (dist u q)) (Nat.sub (Nat.add B b.H) (Nat.add v 1))
        next (Nat.mul 2 k) q (Nat.sub b.H 1) 3 x y m

def fork (b : Batch) (next : Visit) (out : Finish) (r u v d x y m : Nat) : Bool :=
  Nat.ble r (Nat.mul 2 v) ||
  bif hidden b u v then
    let A := Nat.div r 2
    let B := Nat.div (Nat.add r 1) 2
    backX b next A B u v x y m && backY b next out A B u v x y m
  else
    let t := dark b x m u v
    takeStep next out r u v (rotate b.pos false d) x y (Nat.xor m t) &&
    takeStep next out r u v (rotate b.pos true d) x y t

def scan (b : Batch) (out : Finish) : Nat → Visit
  | 0 => fun _ _ _ _ _ _ _ => false
  | f+1 => fork b (scan b out f) out

def insist (b : Batch) (next : Visit) : List Bool → Visit
  | [] => next
  | c::cs => fun r u v d x y m =>
      takeStep (insist b next cs) (fun _ _ _ _ => true)
        r u v (rotate b.pos c d) x y (select b x m u v c)

def runLane (b : Batch) (out : Finish) (D m : Nat) (c : Bool) : Bool :=
  let n := duration b.a
  insist b (scan b out (n-(gap b.a+4))) (prefixWord b.a c) n 1 D 0 0 0 m

def launch (b : Batch) (out : Finish) (D m : Nat) : Bool :=
  runLane b out D m false && (!b.a || runLane b out D m true)

end Paint
end LangtonsAnt.FinitePassage.Span.Ribbon
