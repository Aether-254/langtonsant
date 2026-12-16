import CoveCheck

/-!
Two columns of overhang. The second column admits at most one north
contact at level 13. A certificate may spend that contact when the
column is the leading column, or when it is the first column on tape.

The low two bits of q encode the phase. The remaining bits name an
optional successor for a leading-column spend. Distances are derived,
not supplied separately:

* 0: two remaining columns, contact available
* 1: one remaining column, contact available
* 2: one remaining column, contact spent
* 3: two remaining columns, contact spent
-/
namespace LangtonsAnt.Twelve.Energy.Vent
open WhiteBarrier (dx dy)
open WidthTen (Outcome)

def phase (r : Item) := r.q % 4
def latch (r : Item) := r.q / 4
def reach (r : Item) : Nat := if phase r = 0 ∨ phase r = 3 then 2 else 1
def roof (r : Item) : Nat := if phase r = 0 then 2 else 1
def spent (r : Item) : Prop := 2 ≤ phase r

instance (r : Item) : Decidable (spent r) := by unfold spent; infer_instance

def over (r : Item) : Nat := inputs r (tailSig r.z) 12 &&& guardBits 12 true

def left (n : Nat) (rows : Nat → Item) (r : Item) : Bool :=
  leftCheck r &&
  if phase r = 2 then true
  else if phase r = 1 then
    over r == 0 ||
      let t := rows (latch r)
      decide (latch r < n) && phase t == 2 && t.z == r.z &&
        Cove.high (inputs r (tailSig r.z) 12) t.top true
  else
    Cove.high (inputs r (tailSig r.z) 12) r.top true &&
    (phase r != 0 || (over r &&& r.top == over r))

def lob (r : Item) (e : Int) := phase r == 0 && e == 12 && r.z.testBit 12

def launch (k : Nat) (r : Item) (e : Int) : Outcome :=
  if lob r e then .west (r.z ^^^ 2^12) 12 else Brink.launch false (reach r) k r.z e

def nextPhase (r : Item) (e : Int) (d : Nat) : Nat :=
  if d = 0 then (if lob r e then 3 else phase r)
  else if lob r e || decide (spent r) then 2 else 1

def focus (x h : Int) : Prop := 0 ≤ x ∧ -4 ≤ h ∧ h ≤ 12 ∧ (0 < x ∨ h < 0)

instance (x h : Int) : Decidable (focus x h) := by unfold focus; infer_instance

def addr (x h : Int) := 17*x.toNat+(h+4).toNat

def scan (limit z : Nat) : Nat → Nat → Int → Int → Direction → Bool
  | 0,_,_,_,_ => false
  | k+1,b,x,h,d =>
    if (limit:Int) ≤ x ∧ 12 < h then true
    else if focus x h then
      let i := addr x h
      let d' := turn (Arc.original z x h ^^ b.testBit i) d
      scan limit z k (b ^^^ (1 <<< i)) (x+dx d') (h+dy d') d'
    else false

def retry (r : Item) (e : Int) := scan (roof r) r.z 1024 0 1 e .east

def accept (k : Nat) (r t : Item) (e : Int) (d : Nat) : Bool :=
  let S := r.l.east e
  if S = 0 then true
  else if d = 15 then !gate r.z e.toNat
  else match launch k r e with
  | .wall | .seed => true
  | .timeout => retry r e
  | .west u y =>
    decide (d < reach r) && phase t == nextPhase r e d &&
      if d = 0 then
        u == t.z && transfer S t y .west &&
          (y != 12 || (phase t == 3 && Cove.high S t.top false))
      else (u >>> 13 == t.z) && (t.west (dropped d y)).testBit (u % 8192)

def review (k n : Nat) (rows : Nat → Item) (target : Nat → Int → Nat) (i : Nat) : Bool :=
  let r := rows i
  left n rows r && ports.all (fun e =>
    let h := target i e
    decide (h / 16 < n) && accept k r (rows (h/16)) e (h%16))

def Closed (n k : Nat) (rows : Nat → Item) (target : Nat → Int → Nat) : Prop :=
  Span (review k n rows target) 0 n

theorem Closed.row {n k i : Nat} {rows : Nat → Item} {target : Nat → Int → Nat}
    (h : Closed n k rows target) (hi : i<n) :
    left n rows (rows i) = true ∧
      ∀ e ∈ ports, target i e / 16 < n ∧
        accept k (rows i) (rows (target i e / 16)) e (target i e % 16) = true := by
  simpa only [review,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using
    h i (Nat.zero_le _) hi

#print axioms Closed.row
end LangtonsAnt.Twelve.Energy.Vent
