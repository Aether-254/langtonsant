import TwelveEnergyCheck

/-!
A one-sided energy certificate. q is the distance to the first
unprotected column on the vulnerable side. Unlike the two-sided
passage checker, this one lets a live trajectory travel beyond q.
Only a *hit* on the vulnerable side out there is a timeout.
-/
namespace LangtonsAnt.Twelve.Energy.Brink
open WidthTen (Outcome)

def stop (upper : Bool) (q x h : Nat) : Outcome :=
  if x < q then .wall
  else if upper then (if h == 0 then .wall else .timeout)
  else (if h == 0 then .timeout else .wall)

def roll (upper : Bool) (q : Nat) : Nat → Nat → Nat → Nat → Bool → Outcome
  | 0,_,_,_,_ => .timeout
  | k+1,b,x,h,e =>
    if !inBand h then stop upper q x h
    else if x == 0 then .west b ((h:Int)-1)
    else if isSeed b x h e then .seed
    else
      let base := 13*(x-1)
      let i := base+(h-1)
      let u := b.testBit i == e
      let m := shift h u
      if !inBand m then stop upper q x m
      else
        let j := base+(m-1)
        let r := b.testBit j != u
        roll upper q k (b ^^^ 2^i ^^^ 2^j) (shift x r) (shift m r) r

def launch (upper : Bool) (q k b : Nat) (y : Int) : Outcome :=
  roll upper q k b 1 (y.toNat+1) true

def accept (upper : Bool) (k : Nat) (r t : Item) (e : Int) (d : Nat) : Bool :=
  let A := r.l.east e
  if A = 0 then true
  else if d = 15 then !gate r.z e.toNat
  else match launch upper r.q k r.z e with
  | .wall | .seed => true
  | .timeout => false
  | .west u y =>
      decide (t.q + d ≤ r.q) &&
        if d = 0 then u == t.z && transfer A t y .west
        else
          let b := u >>> (13*(d-1))
          (b >>> 13 == t.z) && (t.west (dropped d y)).testBit (b % 8192)

def review (upper : Bool) (k n : Nat) (rows : Nat → Item)
    (target : Nat → Int → Nat) (i : Nat) : Bool :=
  let r := rows i
  decide (0 < r.q) && leftCheck r && ports.all (fun e =>
    let h := target i e
    decide (h / 16 < n) && accept upper k r (rows (h/16)) e (h%16))

def Closed (upper : Bool) (n k : Nat) (rows : Nat → Item) (target : Nat → Int → Nat) : Prop :=
  Span (review upper k n rows target) 0 n

theorem Closed.row {upper : Bool} {n k i : Nat} {rows : Nat → Item} {target : Nat → Int → Nat}
    (h : Closed upper n k rows target) (hi : i<n) :
    (0 < (rows i).q ∧ leftCheck (rows i) = true) ∧
      ∀ e ∈ ports, target i e / 16 < n ∧
        accept upper k (rows i) (rows (target i e / 16)) e (target i e % 16) = true := by
  simpa only [review,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using
    h i (Nat.zero_le _) hi

#print axioms Closed.row
end LangtonsAnt.Twelve.Energy.Brink
