/-!
A finite search on the white side of an axial record. A move here takes
two ant steps, first vertical then horizontal. At a westward departure
from column 0, stop and branch on the signed vertical distance of the
first return. The omitted side of the board is never inspected. Both
periods use the same board mask and the same budget for departures.
-/

namespace LangtonsAnt.AxialScan

structure Node where
  y : Nat
  r : Nat
  m : Nat
  bits : Nat
  g : Nat

def root (m : Nat) : Node := ⟨64, 52, m, 0, 4⟩

/-- Before attaining column 3 in the early-record case, allow at most
13 pairs of steps per record on average. Otherwise use the endpoint. -/
def need (g m : Nat) : Nat := if Nat.ble 3 m then g else 40-12*m

inductive Stop where
  | dead
  | openPath
  | cut (q : Node)

def vert (y : Nat) (e a : Bool) := if e == a then y+1 else y-1
def horiz (e a b : Bool) := if a == b then !e else e

def walk : Nat → Nat → Nat → Bool → Nat → Nat → Nat → Nat → Stop
  | 0, _, _, _, _, _, _, _ => .openPath
  | fuel+1, x, y, e, r, m, bits, g =>
    if x == g then
      if y == 64 then
        if g == 4 then walk fuel x y e 52 4 bits 8 else .openPath
      else .dead
    else
      let v := max x m
      if Nat.ble (need g v) (r+x) && Nat.ble y (64+r) && Nat.ble 64 (y+r) then
        let j := 128*x+y
        let a := bits.testBit j
        let z := vert y e a
        let k := 128*x+z
        let b := bits.testBit k
        let h := bits ^^^ 2^j ^^^ 2^k
        if horiz e a b then walk fuel (x+1) z true (r-1) v h g
        else if x == 0 then .cut ⟨z, r-1, v, h, g⟩
        else walk fuel (x-1) z false (r-1) v h g
      else .dead

def launch (q : Node) : Stop := walk 110 0 q.y true q.r q.m q.bits q.g

def Stop.pass : Stop → Bool
  | .openPath => false
  | _ => true

def Stop.node : Stop → Node
  | .cut q => q
  | _ => root 0

def count (q : Node) := 2*((q.r+1-need q.g q.m)/2)

def Stop.arity : Stop → Nat
  | .cut q => count q
  | _ => 0

def jump (q : Node) (i : Nat) : Node :=
  let d := 2*(i/2)+1
  ⟨if i % 2 == 0 then q.y-d else q.y+d, q.r-d, q.m, q.bits, q.g⟩

def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && every f n

theorem every_spec {f : Nat → Bool} {n : Nat} :
    every f n = true ↔ ∀ i, i < n → f i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, hu⟩ i hi
      by_cases he : i = n
      · exact he.symm ▸ h
      · exact hu i (by omega)
    · exact fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩

def verify : Nat → Node → Bool
  | 0, q => (launch q).pass
  | k+1, q =>
    let t := launch q
    t.pass && every (fun i => verify k (jump t.node i)) t.arity

/-- Divide only the finite ranges of return choices. The partition can
be chosen by an untrusted generator and does not affect coverage. -/
abbrev range (k : Nat) (q : Node) (a n : Nat) :=
  every (fun i => verify k (jump q (a+i))) n = true

theorem splitRange {k : Nat} {q : Node} {a : Nat} (m n : Nat)
    (hl : range k q a m) (hr : range k q (a+m) n) : range k q a (m+n) := by
  rw [range, every_spec] at hl hr ⊢
  intro i hi
  by_cases h : i < m
  · exact hl i h
  · have := hr (i-m) (by omega)
    rw [show a+m+(i-m) = a+i by omega] at this
    exact this

theorem single {k : Nat} {q : Node} {a : Nat}
    (h : verify k (jump q a) = true) : range k q a 1 := by
  simp [range, every, h]

theorem descend {k : Nat} {q : Node} (n : Nat)
    (ht : (launch q).pass = true ∧ (launch q).arity = n)
    (h : range k (launch q).node 0 n) : verify (k+1) q = true := by
  rw [verify]
  simp only [ht.1, ht.2, Bool.true_and]
  simpa only [range, Nat.zero_add] using h

end LangtonsAnt.AxialScan

