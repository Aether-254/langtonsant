import BrinkCheck
import WhiteBarrier

/-!
If the cheap 13-level replay hits the unprotected side, it can sometimes
be continued to a genuine wall, rather than discarded as a timeout. The
extra cells have not been visited before this launch. Keep the original
13-bit digits of z and a separate flip mask in a 26-bit stride.
-/
namespace LangtonsAnt.Twelve.Energy.Arc
open WhiteBarrier (dx dy)

def focus (up : Bool) (x h : Int) : Prop :=
  if up then 0 < x ∧ 0 ≤ h ∧ h ≤ 23
  else 0 ≤ x ∧ -2 ≤ h ∧ h ≤ 12 ∧ (0 < x ∨ h < 0)

instance (up : Bool) (x h : Int) : Decidable (focus up x h) := by
  unfold focus; split <;> infer_instance

def blocked (up : Bool) (q : Nat) (x h : Int) : Prop :=
  0 < x ∧ (if up then h < 0 ∨ (x < q ∧ 12 < h) else 12 < h)

instance (up : Bool) (q : Nat) (x h : Int) : Decidable (blocked up q x h) := by
  unfold blocked; split <;> infer_instance

def addr (x h : Int) := 26*x.toNat+(h+2).toNat

def original (z : Nat) (x h : Int) : Bool :=
  if 0 ≤ h ∧ h ≤ 12 then z.testBit (13*(x-1).toNat+h.toNat) else false

def scan (up : Bool) (q z : Nat) : Nat → Nat → Int → Int → Direction → Bool
  | 0,_,_,_,_ => false
  | k+1,b,x,h,d =>
    if blocked up q x h then true
    else if focus up x h then
      let i := addr x h
      let d' := turn (original z x h ^^ b.testBit i) d
      scan up q z k (b ^^^ (1 <<< i)) (x+dx d') (h+dy d') d'
    else false

def retry (up : Bool) (r : Item) (e : Int) :=
  scan up r.q r.z 800 0 1 e .east

def accept (k : Nat) (r t : Item) (e : Int) (d : Nat) :=
  Brink.accept true k r t e d || retry true r e

def review (k n : Nat) (rows : Nat → Item) (target : Nat → Int → Nat) (i : Nat) : Bool :=
  let r := rows i
  decide (0 < r.q) && leftCheck r && ports.all (fun e =>
    let h := target i e
    decide (h / 16 < n) && accept k r (rows (h/16)) e (h%16))

def Closed (n k : Nat) (rows : Nat → Item) (target : Nat → Int → Nat) : Prop :=
  Span (review k n rows target) 0 n

theorem Closed.row {n k i : Nat} {rows : Nat → Item} {target : Nat → Int → Nat}
    (h : Closed n k rows target) (hi : i<n) :
    (0 < (rows i).q ∧ leftCheck (rows i) = true) ∧
      ∀ e ∈ ports, target i e / 16 < n ∧
        accept k (rows i) (rows (target i e / 16)) e (target i e % 16) = true := by
  simpa only [review,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using
    h i (Nat.zero_le _) hi

#print axioms Closed.row
end LangtonsAnt.Twelve.Energy.Arc
