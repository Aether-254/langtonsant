import LangtonsAnt

/-!
# Five columns: pricing returns to a horizontal cut

A crossing and the next return cost one unit if horizontally adjacent,
five if separated by three columns. A row can add at most six units
to the price of the excursions into the next row. The table includes
prices for being above this row with one request pending on each cut.
-/

namespace LangtonsAnt.StripFive

inductive Slot where
  | c0 | c1 | c2 | c3 | c4
  deriving DecidableEq

open Slot

def ports (p : Bool) : List Slot :=
  if p then [c1,c3] else [c0,c2,c4]

def fee : Slot → Slot → Nat
  | c0,c3 | c3,c0 | c1,c4 | c4,c1 => 5
  | _,_ => 1

def charge : List Slot → Nat
  | a::b::l => fee a b + charge l
  | _ => 0

structure Row where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool

structure Hop where
  row : Row
  up : Bool
  col : Slot

/-- Enter vertically, move horizontally and then leave vertically.
A side exit has no continuation in the model. -/
def Row.hop (r : Row) (up : Bool) : Slot → Option Hop
  | c0 => if up != r.a then some ⟨⟨!r.a,!r.b,r.c,r.d,r.e⟩, r.b, c1⟩ else none
  | c1 => if up != r.b then some ⟨⟨r.a,!r.b,!r.c,r.d,r.e⟩, r.c, c2⟩
          else some ⟨⟨!r.a,!r.b,r.c,r.d,r.e⟩, !r.a, c0⟩
  | c2 => if up != r.c then some ⟨⟨r.a,r.b,!r.c,!r.d,r.e⟩, r.d, c3⟩
          else some ⟨⟨r.a,!r.b,!r.c,r.d,r.e⟩, !r.b, c1⟩
  | c3 => if up != r.d then some ⟨⟨r.a,r.b,r.c,!r.d,!r.e⟩, r.e, c4⟩
          else some ⟨⟨r.a,r.b,!r.c,!r.d,r.e⟩, !r.c, c2⟩
  | c4 => if up != r.e then none else some ⟨⟨r.a,r.b,r.c,!r.d,!r.e⟩, !r.d, c3⟩

structure Ticket where
  base : Nat
  t0 : Nat
  t1 : Nat
  t2 : Nat
  t3 : Nat
  t4 : Nat
  t5 : Nat

def Ticket.over (t : Ticket) : Slot → Slot → Nat
  | c0,c1 | c1,c0 => t.t0
  | c0,c3 | c1,c2 => t.t1
  | c2,c1 | c1,c4 => t.t2
  | c2,c3 | c3,c0 => t.t3
  | c4,c1 | c3,c2 => t.t4
  | c4,c3 | c3,c4 => t.t5
  | _,_ => 0

def price : Bool → Row → Ticket
  | false, ⟨false,false,false,false,false⟩ => ⟨3, 5, 5, 1, 1, 1, 5⟩
  | false, ⟨true,false,false,false,false⟩ => ⟨1, 3, 3, 3, 0, 7, 3⟩
  | false, ⟨false,true,false,false,false⟩ => ⟨3, 3, 3, 3, 3, 7, 7⟩
  | false, ⟨true,true,false,false,false⟩ => ⟨2, 4, 0, 0, 0, 4, 4⟩
  | false, ⟨false,false,true,false,false⟩ => ⟨3, 5, 5, 1, 1, 1, 1⟩
  | false, ⟨true,false,true,false,false⟩ => ⟨0, 4, 4, 4, 0, 8, 4⟩
  | false, ⟨false,true,true,false,false⟩ => ⟨4, 6, 6, 2, 2, 2, 6⟩
  | false, ⟨true,true,true,false,false⟩ => ⟨2, 4, 4, 0, 0, 0, 4⟩
  | false, ⟨false,false,false,true,false⟩ => ⟨1, 5, 9, 1, 5, 5, 5⟩
  | false, ⟨true,false,false,true,false⟩ => ⟨0, 2, 6, 2, 2, 6, 2⟩
  | false, ⟨false,true,false,true,false⟩ => ⟨2, 6, 10, 2, 6, 6, 6⟩
  | false, ⟨true,true,false,true,false⟩ => ⟨0, 4, 8, 0, 4, 4, 4⟩
  | false, ⟨false,false,true,true,false⟩ => ⟨2, 4, 8, 0, 4, 4, 4⟩
  | false, ⟨true,false,true,true,false⟩ => ⟨0, 2, 6, 2, 2, 6, 2⟩
  | false, ⟨false,true,true,true,false⟩ => ⟨2, 6, 10, 2, 6, 6, 6⟩
  | false, ⟨true,true,true,true,false⟩ => ⟨1, 3, 7, 0, 3, 3, 3⟩
  | false, ⟨false,false,false,false,true⟩ => ⟨5, 7, 7, 3, 3, 3, 3⟩
  | false, ⟨true,false,false,false,true⟩ => ⟨2, 6, 6, 6, 2, 10, 6⟩
  | false, ⟨false,true,false,false,true⟩ => ⟨6, 4, 4, 4, 4, 8, 8⟩
  | false, ⟨true,true,false,false,true⟩ => ⟨4, 6, 2, 2, 2, 6, 6⟩
  | false, ⟨false,false,true,false,true⟩ => ⟨4, 8, 8, 4, 4, 4, 4⟩
  | false, ⟨true,false,true,false,true⟩ => ⟨2, 6, 6, 6, 2, 10, 6⟩
  | false, ⟨false,true,true,false,true⟩ => ⟨6, 8, 8, 4, 4, 4, 4⟩
  | false, ⟨true,true,true,false,true⟩ => ⟨3, 7, 7, 3, 3, 3, 3⟩
  | false, ⟨false,false,false,true,true⟩ => ⟨4, 2, 2, 2, 2, 6, 6⟩
  | false, ⟨true,false,false,true,true⟩ => ⟨2, 4, 4, 4, 0, 8, 4⟩
  | false, ⟨false,true,false,true,true⟩ => ⟨4, 4, 4, 4, 4, 8, 8⟩
  | false, ⟨true,true,false,true,true⟩ => ⟨3, 1, 1, 1, 1, 5, 5⟩
  | false, ⟨false,false,true,true,true⟩ => ⟨4, 6, 6, 2, 2, 2, 2⟩
  | false, ⟨true,false,true,true,true⟩ => ⟨1, 5, 5, 5, 1, 9, 5⟩
  | false, ⟨false,true,true,true,true⟩ => ⟨5, 3, 3, 3, 3, 7, 7⟩
  | false, ⟨true,true,true,true,true⟩ => ⟨3, 5, 1, 1, 1, 5, 5⟩
  | true, ⟨false,false,false,false,false⟩ => ⟨3, 3, 3, 3, 3, 3, 3⟩
  | true, ⟨true,false,false,false,false⟩ => ⟨5, 1, 5, 5, 5, 5, 5⟩
  | true, ⟨false,true,false,false,false⟩ => ⟨1, 3, 3, 3, 3, 3, 3⟩
  | true, ⟨true,true,false,false,false⟩ => ⟨4, 4, 4, 4, 4, 4, 4⟩
  | true, ⟨false,false,true,false,false⟩ => ⟨3, 3, 3, 3, 3, 3, 3⟩
  | true, ⟨true,false,true,false,false⟩ => ⟨4, 2, 6, 6, 6, 6, 6⟩
  | true, ⟨false,true,true,false,false⟩ => ⟨2, 2, 2, 2, 2, 2, 2⟩
  | true, ⟨true,true,true,false,false⟩ => ⟨4, 4, 4, 4, 4, 4, 4⟩
  | true, ⟨false,false,false,true,false⟩ => ⟨3, 5, 5, 5, 5, 5, 1⟩
  | true, ⟨true,false,false,true,false⟩ => ⟨6, 2, 6, 6, 6, 6, 2⟩
  | true, ⟨false,true,false,true,false⟩ => ⟨2, 4, 4, 4, 4, 4, 0⟩
  | true, ⟨true,true,false,true,false⟩ => ⟨4, 6, 6, 6, 6, 6, 2⟩
  | true, ⟨false,false,true,true,false⟩ => ⟨4, 4, 4, 4, 4, 4, 0⟩
  | true, ⟨true,false,true,true,false⟩ => ⟨6, 2, 6, 6, 6, 6, 2⟩
  | true, ⟨false,true,true,true,false⟩ => ⟨2, 4, 4, 4, 4, 4, 0⟩
  | true, ⟨true,true,true,true,false⟩ => ⟨5, 5, 5, 5, 5, 5, 1⟩
  | true, ⟨false,false,false,false,true⟩ => ⟨1, 1, 1, 1, 1, 1, 1⟩
  | true, ⟨true,false,false,false,true⟩ => ⟨2, 0, 4, 4, 4, 4, 4⟩
  | true, ⟨false,true,false,false,true⟩ => ⟨0, 0, 0, 0, 0, 0, 0⟩
  | true, ⟨true,true,false,false,true⟩ => ⟨2, 2, 2, 2, 2, 2, 2⟩
  | true, ⟨false,false,true,false,true⟩ => ⟨0, 2, 2, 2, 2, 2, 2⟩
  | true, ⟨true,false,true,false,true⟩ => ⟨2, 0, 4, 4, 4, 4, 4⟩
  | true, ⟨false,true,true,false,true⟩ => ⟨0, 0, 0, 0, 0, 0, 0⟩
  | true, ⟨true,true,true,false,true⟩ => ⟨1, 3, 3, 3, 3, 3, 3⟩
  | true, ⟨false,false,false,true,true⟩ => ⟨2, 2, 2, 2, 2, 2, 2⟩
  | true, ⟨true,false,false,true,true⟩ => ⟨4, 0, 4, 4, 4, 4, 4⟩
  | true, ⟨false,true,false,true,true⟩ => ⟨0, 2, 2, 2, 2, 2, 2⟩
  | true, ⟨true,true,false,true,true⟩ => ⟨3, 3, 3, 3, 3, 3, 3⟩
  | true, ⟨false,false,true,true,true⟩ => ⟨2, 2, 2, 2, 2, 2, 2⟩
  | true, ⟨true,false,true,true,true⟩ => ⟨3, 1, 5, 5, 5, 5, 5⟩
  | true, ⟨false,true,true,true,true⟩ => ⟨1, 1, 1, 1, 1, 1, 1⟩
  | true, ⟨true,true,true,true,true⟩ => ⟨3, 3, 3, 3, 3, 3, 3⟩

def Row.pay (r : Row) (p up : Bool) (x a : Slot) : Nat :=
  match r.hop up x with
  | none => 0
  | some z =>
    if z.up then (price p z.row).over a z.col else fee a z.col + (price p z.row).base

def fair (p : Bool) (r : Row) : Bool :=
  let t := price p r
  decide (t.base ≤ 6) &&
  (ports p).all fun x =>
    decide (r.pay p true x x ≤ t.base) &&
      (ports p).all fun a => (ports (!p)).all fun b =>
        decide (r.pay p false x a ≤ fee b x + t.over a b)

set_option maxHeartbeats 3000000 in
theorem checked : ∀ p a b c d e : Bool, fair p ⟨a,b,c,d,e⟩ = true := by
  decide +kernel

theorem row_bound (p : Bool) (r : Row) :
    (price p r).base ≤ 6 ∧ ∀ x ∈ ports p,
      r.pay p true x x ≤ (price p r).base ∧
      ∀ a ∈ ports p, ∀ b ∈ ports (!p), r.pay p false x a ≤ fee b x + (price p r).over a b := by
  have h : fair p r = true := checked p r.a r.b r.c r.d r.e
  simpa only [fair,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using h

end LangtonsAnt.StripFive
