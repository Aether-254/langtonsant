import RecordPrimitive
import BlankHighway

/-!
# The two-block record stencil of the certified standard word

This check follows turns, not a whole board. It starts from a
one-point box at the word origin. Previous history can erase a flag
from this computation, but cannot add one. All four incoming headings
are checked, so the resulting untagged phase list needs no rotation.
-/
namespace LangtonsAnt.FinitePassage.Span.Stencil

structure Trace where
  pos : Point
  dir : Direction
  lo : Point
  hi : Point
  marks : List Nat

def origin (d : Direction) : Trace := ⟨(0,0),d,(0,0),(0,0),[]⟩

def beyond (w : Trace) (p : Point) : Bool :=
  decide (p.1<w.lo.1 ∨ w.hi.1<p.1 ∨ p.2<w.lo.2 ∨ w.hi.2<p.2)

def advance (w : Trace) (i : Nat) (read : Bool) : Trace :=
  let d := turn read w.dir
  let p := move w.pos d
  ⟨p,d,(min w.lo.1 p.1,min w.lo.2 p.2),(max w.hi.1 p.1,max w.hi.2 p.2),
    if beyond w p then i::w.marks else w.marks⟩

def word : Nat := 967482604049476582606230535435

set_option maxRecDepth 8192 in
theorem bits_checked : checkTrace highwaySeed ((List.range 104).map (word.testBit ·))=true := by
  decide +kernel

theorem bits (i : Nat) : certifiedColor i=word.testBit (i%104) := by
  have h := checkTrace_sound bits_checked (i%104)
    (by rw [List.length_map,List.length_range];exact Nat.mod_lt _ (by decide))
  rw [←highwaySeed_exact_reads,highwaySeed_reads,h,List.getElem?_map,
    List.getElem?_range (Nat.mod_lt _ (by decide))]
  rfl

def trace (d : Direction) : Nat → Trace
  | 0 => origin d
  | n+1 => advance (trace d n) n (word.testBit (n%104))

def offsets : List Nat := [4,37,47,94]

def possible (i : Nat) : Bool := offsets.contains i

theorem listed : (List.range 104).filter possible=offsets := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem checked (d : Direction) :
    (trace d 104).pos.1.natAbs=2 ∧ (trace d 104).pos.2.natAbs=2 ∧
    (trace d 208).marks=[198,151,141,108,94,74,52,47,37,31,21,19,9,4,3,2,1,0] := by
  cases d <;> decide +kernel

theorem late_possible {i : Nat} {d : Direction} (hi : 104+i∈(trace d 208).marks) :
    possible i=true := by
  rw [(checked d).2.2] at hi
  simp [possible,offsets] at *
  omega

end LangtonsAnt.FinitePassage.Span.Stencil

#print axioms LangtonsAnt.FinitePassage.Span.Stencil.bits
#print axioms LangtonsAnt.FinitePassage.Span.Stencil.checked
#print axioms LangtonsAnt.FinitePassage.Span.Stencil.late_possible
