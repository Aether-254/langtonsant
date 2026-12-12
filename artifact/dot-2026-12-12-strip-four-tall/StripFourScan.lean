import StripFourRates

/-!
# Checking the excess table

Ordinary rows telescope against the next row. At the unique starting
row (`hub`), the upper and lower depths may be split 13 ways. The
constant 117 is the required saving across the two sides in addition
to all time spent departing this starting row.
-/

namespace LangtonsAnt.StripFour.Tariff
open Return

def covers : Nat → Trie → Trie → Rate → Bool
  | 0,t,u,_ => !t.live || !u.live
  | k+1,t,u,a => !t.live || !u.live ||
    (a.live && covers k (t.next false) (u.next true) (a.next false) &&
      covers k (t.next true) (u.next false) (a.next true))

def test (hub : Bool) (a b : Rate) (c : Nat) : Bool :=
  (List.range 13).all fun i =>
    if hub then decide (117+c ≤ a.fee i + b.fee (12-i))
    else decide (a.fee i+c ≤ b.fee (i-1)+34)

def swap (hub x : Bool) : Bool := if hub then !x else x

def scan (hub : Bool) : Nat → Rate → Rate → Row → Place → Nat → Bool
  | 0,a,b,_,_,_ => !a.live || !b.live
  | n+1,a,b,r,q,c =>
    !a.live || !b.live || (match q with
    | .below =>
      test hub a b c &&
      (scan hub n (a.next (swap hub false)) b r (.here true false) c &&
       scan hub n (a.next (swap hub true)) b r (.here true true) c)
    | .above =>
      test hub a b c &&
      (scan hub n a (b.next true) r (.here false false) c &&
       scan hub n a (b.next false) r (.here false true) c)
    | .here d x =>
      if r.legal d x then
        test hub a b (c+1) && (if r.out d x then
          scan hub n a (b.next (!r.edge d x)) (r.next d x) .above (c+2)
        else scan hub n (a.next (swap hub (r.edge d x))) b (r.next d x) .below (c+2))
      else test hub a b c)

def signs (r : Row) : Bool :=
  scan false 48 rate rate r .below 0 &&
  ((scan true 48 rate rate r (.here true false) 0 &&
    scan true 48 rate rate r (.here true true) 0) &&
   (scan true 48 rate rate r (.here false false) 0 &&
    scan true 48 rate rate r (.here false true) 0)) &&
  ((scan true 48 (rate.next false) rate r .below 1 &&
    scan true 48 (rate.next true) rate r .below 1) &&
   (scan true 48 rate (rate.next false) r .above 1 &&
    scan true 48 rate (rate.next true) r .above 1))

set_option maxHeartbeats 8000000 in
theorem coverage : ∀ x : Bool, covers 22 (root.next x) root (rate.next x)=true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem signs_00 : ∀ c d : Bool, signs ⟨false,false,c,d⟩=true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem signs_01 : ∀ c d : Bool, signs ⟨false,true,c,d⟩=true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem signs_10 : ∀ c d : Bool, signs ⟨true,false,c,d⟩=true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem signs_11 : ∀ c d : Bool, signs ⟨true,true,c,d⟩=true := by
  decide +kernel

theorem verified (a b c d : Bool) : signs ⟨a,b,c,d⟩=true := by
  cases a <;> cases b
  · exact signs_00 c d
  · exact signs_01 c d
  · exact signs_10 c d
  · exact signs_11 c d

end LangtonsAnt.StripFour.Tariff
