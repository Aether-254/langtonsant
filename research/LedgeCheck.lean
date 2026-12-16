import BrinkCheck

/-!
The strip is rising. At the first two cuts the western K=4 triangle
need not fit above the floor. Accept every western launch there. For
the replay to the east the cut is already one column farther on, so
its gate is available one phase earlier. Neither phase nor remaining
distance is trusted: both are checked on every transition.
-/
namespace LangtonsAnt.Twelve.Energy.Ledge

def phase (r : Item) := r.q / 65536

def unpack (r : Item) : Item := {r with q := r.q % 65536}

def allWest (r : Item) := r.low ||| r.mid ||| r.top ||| r.l.w

def left (r : Item) : Bool :=
  if 2 ≤ phase r then leftCheck r
  else allWest r == 0 || ports.all (fun e => transfer (allWest r) r e .east)

def accept (k : Nat) (r t : Item) (e : Int) (d : Nat) : Bool :=
  decide (phase t ≤ phase r + d) && decide (d = 15 → 1 ≤ phase r) &&
    Brink.accept true k (unpack r) (unpack t) e d

def review (k n : Nat) (rows : Nat → Item) (target : Nat → Int → Nat) (i : Nat) : Bool :=
  let r := rows i
  decide (0 < (unpack r).q) && left r && ports.all (fun e =>
    let h := target i e
    decide (h / 16 < n) && accept k r (rows (h/16)) e (h%16))

def Closed (n k : Nat) (rows : Nat → Item) (target : Nat → Int → Nat) : Prop :=
  Span (review k n rows target) 0 n

theorem Closed.row {n k i : Nat} {rows : Nat → Item} {target : Nat → Int → Nat}
    (h : Closed n k rows target) (hi : i<n) :
    (0 < (unpack (rows i)).q ∧ left (rows i) = true) ∧
      ∀ e ∈ ports, target i e / 16 < n ∧
        accept k (rows i) (rows (target i e / 16)) e (target i e % 16) = true := by
  simpa only [review,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using
    h i (Nat.zero_le _) hi

#print axioms Closed.row
end LangtonsAnt.Twelve.Energy.Ledge
